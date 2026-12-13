import assert from "node:assert/strict";
import { test } from "node:test";
import fc from "fast-check";
import { ofNat, negSucc, intInductor } from "./integers.mjs";

const skipped = () => assert.fail("unselected branch");
const identity = (x) => x;
const split = (z, p, q) => intInductor(null, p, q, z);
test("integer induction reduces at a known sign and keeps neutral subjects intact", () => {
  const motive = { name: "C" };
  const n = { name: "n" };
  assert.equal(intInductor(motive, identity, skipped, ofNat(n)), n);
  assert.equal(intInductor(motive, skipped, identity, negSucc(n)), n);
  assert.equal(intInductor(motive, identity, skipped, 0n), 0n);
  assert.equal(intInductor(motive, skipped, identity, -1n), 0n);
  assert.equal(intInductor(motive, skipped, identity, -7n), 6n);
  // A user term with the same fields is not a registered introduction.
  const subject = { ...ofNat(n) };
  const result = intInductor(motive, skipped, skipped, subject);
  assert.deepEqual(result, {
    kind: "IntInductor",
    motive,
    nonnegative: skipped,
    negative: skipped,
    subject,
  });
  assert.equal(result.subject, subject);
  assert.throws(() => ofNat(-1n), /Nat/);
  assert.throws(() => negSucc(0), /Nat/);
  assert.throws(() => intInductor(motive, skipped, skipped, 0), /integer/);
});

// Interpret the four sign combinations of builtin.sp using compact Nat
// operations. Compare with independent signed BigInt operations, including
// magnitudes for which iterating one successor at a time is impractical.
function difference(a, b) {
  return a >= b ? ofNat(a - b) : negSucc(b - a - 1n);
}
function bySign(x, y) {
  return split(
    x,
    (a) =>
      split(
        y,
        (b) => [ofNat(a + b), a <= b],
        (b) => [difference(a, b + 1n), false],
      ),
    (a) =>
      split(
        y,
        (b) => [difference(b, a + 1n), true],
        (b) => [negSucc(a + b + 1n), b <= a],
      ),
  );
}

function check(x, y) {
  assert.equal(intInductor(null, ofNat, negSucc, x), x);
  assert.deepEqual(bySign(x, y), [x + y, x <= y]);
  const [, reverse] = bySign(y, x);
  assert.equal(!reverse, x < y);
}

test("closed integer introductions, addition and order agree with mathematical integers", () => {
  for (const x of [-2n, -1n, 0n, 1n, 254n, 255n, 256n, -(1n << 2048n), 1n << 2048n])
    for (const y of [-1n, 0n, 1n, x, -x, -x - 1n, -x + 1n]) check(x, y);
  fc.assert(fc.property(fc.bigInt(), fc.bigInt(), check));
});
