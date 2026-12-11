type Reader { pub field read: () -> Int; }
type Stored <: Reader {
    pub field stored: Int;
    pub method read() -> Int { self.stored }
}
fn rebuild(s: Stored) -> (Stored { stored: s.stored } ~= s) { refl }
fn as_reader(s: Stored) -> Reader { s }
fn bind_once(s: Stored) -> (as_reader(s) ~= Reader { read: s.read }) { refl }
fn lift(x: Stored, y: Stored, p: x.stored ~= y.stored) -> (
    as_reader(x) ~= as_reader(y)
) { @i => Reader { read: () => p@i } }
