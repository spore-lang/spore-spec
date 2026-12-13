import assert from "node:assert/strict";
import { test } from "node:test";
import fc from "fast-check";
import { reduceIntegerDivision } from "./integer-division.mjs";

test("closed integer reduction uses the unique nonnegative remainder for either divisor sign", () => {
  for (const [x, y, quotient, remainder] of [
    [7n, 3n, 2n, 1n],
    [-7n, 3n, -3n, 2n],
    [7n, -3n, -2n, 1n],
    [-7n, -3n, 3n, 2n],
    [-6n, -3n, 2n, 0n],
    [0n, -1n, 0n, 0n],
    [36893488147419103232n, 2n, 18446744073709551616n, 0n],
  ])
    assert.deepEqual(reduceIntegerDivision(x, y), { quotient, remainder });
  assert.throws(() => reduceIntegerDivision(1n, 0n), /Int.NonZero/);
  assert.throws(() => reduceIntegerDivision(1n, 1), /Int.NonZero/);
  fc.assert(
    fc.property(
      fc.bigInt(),
      fc.bigInt().filter((v) => v !== 0n),
      (x, y) => {
        const { quotient, remainder } = reduceIntegerDivision(x, y);
        assert.equal(x, y * quotient + remainder);
        assert.ok(0n <= remainder && remainder < (y < 0n ? -y : y));
      },
    ),
  );
});
