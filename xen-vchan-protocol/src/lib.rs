//! Native libxenvchan client decisions for two external 4096-byte rings.
//! The ABI is Xen 4.20.4 public/io/libxenvchan.h (MIT). No Qubes protocol,
//! application port, policy identity or translated Linux driver lives here.
//! A descriptor or plan is an observation, not memory or peer authority.
//!
//! This deliberately supports order 12 in both directions, as used by the
//! pinned QubesDB server. Inline and larger rings are rejected before mapping
//! data. A fresh connection requires empty counters and an unconnected client;
//! restarting a half-consumed stream requires a freshly initialized server.

#![no_std]
#![warn(missing_docs)]

use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use xen_guest_core::counters::distance;
use xen_guest_core::counters::{distance_value, next_index};

verus! {

/// Exactly one mapped page for each byte direction.
pub const PAGE: usize = 4096;

/// Native little-endian 32-bit word in a private bootstrap snapshot.
pub open spec fn word(bytes: Seq<u8>, at: int) -> int {
    vstd::bytes::spec_u32_from_le_bytes(bytes.subrange(at, at+4)) as int
}

/// Decode one fixed native word without dereferencing peer memory.
fn get(bytes: &[u8; 32], at: usize) -> (value: u32)
    requires at <= 28,
    ensures value == word(bytes@, at as int),
{
    vstd::bytes::u32_from_le_bytes(&bytes[at..at+4])
}

/// A fresh native server bootstrap for this supported bounded profile.
pub open spec fn fresh(bytes: Seq<u8>) -> bool {
    bytes.len() == 32
        && word(bytes, 0) == 0 && word(bytes, 4) == 0
        && word(bytes, 8) == 0 && word(bytes, 12) == 0
        && bytes[16] == 12 && bytes[17] == 0
        && bytes[18] == 12 && bytes[19] == 0
        && bytes[20] == 2 && bytes[21] == 1
}

/// Privately retained grant labels. Mapping authority still comes from the
/// exact caller-selected server and the runtime's exclusive connection owner.
pub struct Layout {
    /// Client-write/server-read page, copied once from native grants[0].
    outgoing: u32,
    /// Client-read/server-write page, copied once from native grants[1].
    incoming: u32,
}

impl Layout {
    /// Exact outgoing grant claim in the validated bootstrap snapshot.
    pub closed spec fn outgoing(&self) -> u32 { self.outgoing }

    /// Exact incoming grant claim in the validated bootstrap snapshot.
    pub closed spec fn incoming(&self) -> u32 { self.incoming }

    /// Accept only a fresh, supported native bootstrap. Notifications are
    /// mutable hints and are not used as authority or addresses.
    pub fn decode(bytes: &[u8; 32]) -> (layout: Option<Self>)
        ensures match layout {
            Some(value) => fresh(bytes@)
                && value.outgoing() == word(bytes@, 24)
                && value.incoming() == word(bytes@, 28),
            None => !fresh(bytes@),
        },
    {
        if get(bytes, 0) != 0 || get(bytes, 4) != 0
            || get(bytes, 8) != 0 || get(bytes, 12) != 0
            || bytes[16] != 12 || bytes[17] != 0
            || bytes[18] != 12 || bytes[19] != 0
            || bytes[20] != 2 || bytes[21] != 1 { return None; }
        Some(Self { outgoing: get(bytes, 24), incoming: get(bytes, 28) })
    }

    /// Outgoing label for mapping within this same authorized server lifetime.
    pub fn send_grant(&self) -> (grant: u32)
        ensures grant == self.outgoing(),
    { self.outgoing }

    /// Incoming label for mapping within this same authorized server lifetime.
    pub fn receive_grant(&self) -> (grant: u32)
        ensures grant == self.incoming(),
    { self.incoming }
}

/// One bounded copy in one exclusively owned native ring. The adapter holds
/// that queue owner from planning through copying and publication; a modulo
/// counter alone cannot distinguish separate owners or a complete u32 cycle.
pub struct Window {
    /// Locally owned producer or consumer from before any bytes were copied.
    start: u32,
    /// Exact count authorized by peer occupancy and caller buffer capacity.
    count: u16,
}

impl Window {
    /// All byte offsets remain inside one permanently mapped data page.
    pub closed spec fn valid(&self) -> bool { self.count <= PAGE }

    /// Private counter this plan must advance exactly once after copying.
    pub closed spec fn start(&self) -> u32 { self.start }

    /// Authorized number of copied bytes, including a legitimate empty plan.
    pub closed spec fn count(&self) -> u16 { self.count }

    /// Number of private/shared byte copies to perform.
    pub fn len(&self) -> (count: usize)
        requires self.valid(), ensures count == self.count(), count <= PAGE,
    { self.count as usize }

    /// Whether this snapshot requires no copy or index publication.
    pub fn is_empty(&self) -> (empty: bool)
        ensures empty == (self.count() == 0),
    { self.count == 0 }

    /// Return only an offset authorized by this exact plan.
    pub fn offset(&self, index: usize) -> (offset: Option<usize>)
        requires self.valid(),
        ensures match offset {
            Some(value) => index < self.count() && value < PAGE
                && value == (self.start() as int + index) % (PAGE as int),
            None => index >= self.count(),
        },
    {
        if index >= self.count as usize { return None; }
        let offset = (self.start as usize % PAGE + index) % PAGE;
        proof {
            assert((self.start as int % 4096 + index as int) % 4096
                == (self.start as int + index as int) % 4096) by (nonlinear_arith);
        }
        Some(offset)
    }

    /// Consume a plan only after its exact bytes were copied. Xen publication
    /// ordering and correspondence with the real queue remain adapter duties.
    pub fn finish(self) -> (next: u32)
        requires self.valid(),
        ensures next as int == (self.start() as int + self.count()) % 0x1_0000_0000int,
    { next_index(self.start, self.count) }
}

/// Plan one native client write, rejecting observed local-index tampering and
/// impossible occupancy. Empty means backpressure; corruption returns None.
pub fn send(local: u32, producer: u32, consumer: u32, limit: usize) -> (plan: Option<Window>)
    ensures match plan {
        Some(value) => value.valid() && value.start() == local && producer == local
            && distance(producer, consumer) <= PAGE && value.count() <= limit
            && value.count() == if limit < PAGE - distance(producer, consumer) { limit as int }
                else { PAGE - distance(producer, consumer) },
        None => local != producer || distance(producer, consumer) > PAGE,
    },
{
    if local != producer { return None; }
    let used = distance_value(producer, consumer);
    if used > PAGE as u64 { return None; }
    let free = PAGE - used as usize;
    let count = if limit < free { limit } else { free };
    Some(Window { start: local, count: count as u16 })
}

/// Plan one native client read from a private index snapshot. Shared bytes
/// are copied through the plan once, never validated and subsequently reread.
pub fn receive(local: u32, consumer: u32, producer: u32, limit: usize) -> (plan: Option<Window>)
    ensures match plan {
        Some(value) => value.valid() && value.start() == local && consumer == local
            && distance(producer, consumer) <= PAGE && value.count() <= limit
            && value.count() == if limit < distance(producer, consumer) { limit as int }
                else { distance(producer, consumer) },
        None => local != consumer || distance(producer, consumer) > PAGE,
    },
{
    if local != consumer { return None; }
    let ready = distance_value(producer, consumer);
    if ready > PAGE as u64 { return None; }
    let count = if limit < ready as usize { limit } else { ready as usize };
    Some(Window { start: local, count: count as u16 })
}

/// Native stream lifetime, independent of grants/events or application records.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Phase {
    /// Resource charging precedes partial bootstrap effects.
    Opening,
    /// Native bootstrap completed and both directions admit byte operations.
    Connected,
    /// A known server close is terminal for stream data, but cleanup is allowed.
    PeerClosed,
    /// Explicit cleanup has begun; no byte operation may resume.
    Closing,
    /// Every fallible withdrawal has confirmed completion.
    Released,
    /// Uncertain effect, malformed peer state or illegal transition.
    Failed,
}

/// Peer flags or the current stream phase prohibit a live observation.
/// The lifetime is failed and must remain quarantined until owner teardown.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InvalidState;

/// One native stream lifetime. A peer cannot revive an observed close by
/// changing its shared live byte back to one; reconnect requires another owner.
pub struct Life {
    /// Sole sequencing decision; runtime fields track effects, not admission.
    phase: Phase,
}

impl Life {
    /// This charged lifetime has not completed its original bootstrap.
    pub closed spec fn is_opening(&self) -> bool { matches!(self.phase, Phase::Opening) }

    /// Stream currently admits byte operations.
    pub closed spec fn live(&self) -> bool { matches!(self.phase, Phase::Connected) }

    /// Known peer close remains terminal for data while explicit close is possible.
    pub closed spec fn peer_closed(&self) -> bool { matches!(self.phase, Phase::PeerClosed) }

    /// Uncertain state prohibits automatic cleanup/replay and any reopening.
    pub closed spec fn failed(&self) -> bool { matches!(self.phase, Phase::Failed) }

    /// Resource-release stage has begun, independently of individual syscall results.
    pub closed spec fn closing(&self) -> bool { matches!(self.phase, Phase::Closing) }

    /// All resources have confirmed release and the runtime may return its charge.
    pub closed spec fn released(&self) -> bool { matches!(self.phase, Phase::Released) }

    /// Create a new charged lifetime before its first mapping/binding effect.
    pub fn opening() -> (life: Self)
        ensures !life.live() && !life.failed() && !life.peer_closed() && !life.released(),
    { Self { phase: Phase::Opening } }

    /// Admit data only after the runtime confirms every bootstrap effect. A
    /// rejected or repeated completion never revives an older lifetime.
    pub fn opened(&mut self, complete: bool) -> (accepted: bool)
        ensures accepted == (old(self).is_opening() && complete),
            accepted ==> final(self).live(),
            !accepted ==> final(self).failed(),
    {
        if matches!(self.phase, Phase::Opening) && complete { self.phase = Phase::Connected; true }
        else { self.phase = Phase::Failed; false }
    }

    /// Whether the original metadata mapping may still be observed for a live
    /// stream or a known peer close. Failed/partially opened owners are excluded.
    pub fn can_observe(&self) -> (yes: bool)
        ensures yes == (self.live() || self.peer_closed()),
    { matches!(self.phase, Phase::Connected) || matches!(self.phase, Phase::PeerClosed) }

    /// Interpret one private native live-byte snapshot. An observed peer close
    /// is terminal even if the shared byte later changes; impossible byte values
    /// or alteration of the client-owned live byte quarantine this lifetime.
    pub fn observe(&mut self, client: u8, server: u8) -> (state: Result<bool, InvalidState>)
        ensures match state {
            Ok(true) => old(self).live() && client == 1 && server == 1 && final(self).live(),
            Ok(false) => final(self).peer_closed()
                && (old(self).peer_closed() || (old(self).live() && client == 1 && server == 0)),
            Err(_) => final(self).failed(),
        },
            old(self).peer_closed() ==> matches!(state, Ok(false)),
            old(self).live() && client == 1 && server == 1 ==> matches!(state, Ok(true)),
            old(self).live() && client == 1 && server == 0 ==> matches!(state, Ok(false)),
    {
        if matches!(self.phase, Phase::PeerClosed) { return Ok(false); }
        if matches!(self.phase, Phase::Connected) && client == 1 {
            if server == 1 { return Ok(true); }
            if server == 0 { self.phase = Phase::PeerClosed; return Ok(false); }
        }
        self.phase = Phase::Failed;
        Err(InvalidState)
    }

    /// Begin cleanup exactly once after a complete open or a known peer close.
    pub fn close(&mut self) -> (accepted: bool)
        ensures accepted == (old(self).live() || old(self).peer_closed()),
            accepted ==> final(self).closing(), !accepted ==> final(self).failed(),
    {
        if matches!(self.phase, Phase::Connected) || matches!(self.phase, Phase::PeerClosed) {
            self.phase = Phase::Closing; true
        } else { self.phase = Phase::Failed; false }
    }

    /// Return the resource charge only after every actual withdrawal succeeded.
    /// Ambiguous completion cannot reopen the stream or retry cleanup silently.
    pub fn finish(&mut self, complete: bool) -> (released: bool)
        ensures released == (old(self).closing() && complete),
            released ==> final(self).released(), !released ==> final(self).failed(),
    {
        if matches!(self.phase, Phase::Closing) && complete { self.phase = Phase::Released; true }
        else { self.phase = Phase::Failed; false }
    }

    /// Retain uncertainty; no later data operation or open completion is admitted.
    pub fn fail(&mut self)
        ensures final(self).failed(),
    { self.phase = Phase::Failed; }
}

}
