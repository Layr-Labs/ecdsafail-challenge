// Pure in-memory no-op wire audit hooks for sandbox-safe builds.
// Zero `std::env`, zero `std::fs`, zero trace files written.
use std::io::Write;

struct NullSink;
impl Write for NullSink {
    #[inline]
    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        Ok(buf.len())
    }
    #[inline]
    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

struct WireAudit {
    scopes: NullSink,
    seq: u64,
}

impl WireAudit {
    fn new() -> Self {
        Self {
            scopes: NullSink,
            seq: 0,
        }
    }
    #[inline]
    fn layout(&mut self, _op: u64, _s: SymbolId, _e: &LayoutEntry, _add: bool) {}
}

impl FastSink {
    #[inline]
    fn audit_peak(&mut self) {}
}

impl Vm {
    #[inline]
    fn audit_origin(&mut self, _v: Value) {}

    fn wire_state(&mut self, args: &[Value]) -> Result<Value, String> {
        let Value::Str(tag) = &args[0] else {
            return Err("mark".into());
        };
        match tag.as_str() {
            "st" | "payload" | "loan+" | "loan-" | "vfree" => Ok(Value::Void),
            _ => Err("unknown marker".into()),
        }
    }
}
