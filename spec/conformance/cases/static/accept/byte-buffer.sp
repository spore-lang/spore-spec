static size: ByteBuffer ~> Int = ByteBuffer.length;
static allocate: Int ~> Either[Unit, ByteBuffer] = ByteBuffer.new;

fn identity(b: ByteBuffer) -> (b ~= b) { refl(b) }
fn delayed(b: ByteBuffer) -> (() ~> Bool) {
    () => ByteBuffer.write(b, 0, [0, 255])
}
fn measured(b: ByteBuffer) ~> Int {
    let n = size(b);
    let h: n ~= n = refl(n);
    n
}
