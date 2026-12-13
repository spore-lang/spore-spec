// D-lit on closed, checked Int operands. A zero here is an invalid input to
// the reducer: it must have been rejected while checking Int.NonZero.
export function reduceIntegerDivision(x, y) {
  if (typeof x !== "bigint" || typeof y !== "bigint" || y === 0n)
    throw new TypeError("expected closed Int and Int.NonZero operands");
  // BigInt truncates towards zero. Adjust the remainder before exact division.
  const trunc = x % y;
  const remainder = trunc < 0n ? trunc + (y < 0n ? -y : y) : trunc;
  return { quotient: (x - remainder) / y, remainder };
}
