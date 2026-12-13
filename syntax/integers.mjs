// S-integer-model after primitive identity and typing have been checked.
// Closed Int and Nat are compact BigInts. The caller supplies term objects
// for open arguments, including a neutral Nat under a known sign.
class Introduction {
  constructor(negative, index) {
    this.negative = negative;
    this.index = index;
    Object.freeze(this);
  }

  eliminate(nonnegative, negative) {
    return (this.negative ? negative : nonnegative)(this.index);
  }
}

function introduce(negative, index) {
  if (typeof index === "bigint" && index >= 0n) return negative ? -index - 1n : index;
  if (index && typeof index === "object") return new Introduction(negative, index);
  throw new TypeError("expected a Nat index or an open term");
}

export const ofNat = (index) => introduce(false, index);
export const negSucc = (index) => introduce(true, index);

export function intInductor(motive, nonnegative, negative, subject) {
  if (typeof subject === "bigint")
    return subject >= 0n ? nonnegative(subject) : negative(-subject - 1n);
  if (subject instanceof Introduction) return subject.eliminate(nonnegative, negative);
  if (subject && typeof subject === "object")
    return { kind: "IntInductor", motive, nonnegative, negative, subject };
  throw new TypeError("expected an integer or an open term");
}
