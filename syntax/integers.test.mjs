import assert from "node:assert/strict";
import { test } from "node:test";
import fc from "fast-check";
import { ofNat, negSucc, intInductor } from "./integers.mjs";

const skipped = () => assert.fail("unselected branch");
const identity = (x) => x;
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

function checkCompact(n) {
  assert.equal(ofNat(n), n);
  assert.equal(negSucc(n), -n - 1n);
  assert.equal(intInductor(null, identity, skipped, n), n);
  assert.equal(intInductor(null, skipped, identity, -n - 1n), n);
}

test("compact signed integers round-trip through the eliminator at arbitrary precision", () => {
  for (const n of [0n, 1n, 255n, 1n << 2048n]) checkCompact(n);
  fc.assert(fc.property(fc.bigInt({ min: 0n }), checkCompact));
});
