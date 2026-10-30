//! Native libxenvchan client decisions; Xen effects and scheduling stay with
//! the runtime owner. The checked plans never expose shared-memory references.
pub use xen_vchan_protocol::*;
