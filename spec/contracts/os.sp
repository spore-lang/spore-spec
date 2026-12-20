@doc.module("""
The minimal operating-system data contract shared by platform host channels.
Path, result and file APIs belong to the standard library, not to this specification.
""")

## A byte value from zero up to but excluding 256. Host channels carry `List[Byte]`.
pub static Byte: Type@<0> = Int when (Int.le(0, self), Int.lt(self, 256));
