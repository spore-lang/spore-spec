fn bad(b: ByteBuffer) ~> Bool { ByteBuffer.write(b, 0, [256]) }
