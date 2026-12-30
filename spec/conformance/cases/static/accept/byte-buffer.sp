static size: ByteBuffer ~> Int = ByteBuffer.length;
static allocate: Int ~> Option[ByteBuffer] = ByteBuffer.new;

fn identity(b: ByteBuffer) -> (b ~= b) { refl(b) }
fn delayed(b: ByteBuffer) -> (() ~> Bool) {
    () => ByteBuffer.write(b, 0, [0u8, 255u8])
}
fn measured(b: ByteBuffer) ~> Int {
    let n = size(b);
    let h: n ~= n = refl(n);
    n
}
