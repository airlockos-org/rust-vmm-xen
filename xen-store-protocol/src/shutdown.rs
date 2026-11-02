//! Exact standard Xen toolstack commands supported by a poweroff-only guest.
//! Other requests, including suspend and reboot, must remain unacknowledged.

use vstd::prelude::*;

verus! {

broadcast use { vstd::seq_lib::group_seq_properties, vstd::seq::Seq::lemma_as_ref_index };

/// Accept complete poweroff/halt commands, without prefixes or trailing bytes.
pub fn poweroff(command: &[u8]) -> (requested: bool)
    ensures requested == (command@ == b"poweroff"@ || command@ == b"halt"@),
{
    if *command == *b"poweroff".as_slice() {
        proof { assert(command@ =~= b"poweroff"@); }
        true
    } else if *command == *b"halt".as_slice() {
        proof { assert(command@ =~= b"halt"@); }
        true
    } else {
        false
    }
}

}
