# Normative preloaded overload sets and operator declarations for Spore's concrete syntax.
# Concrete standard library implementations live outside this specification repository.

pub overload add { Int.add; Nat.plus; Rat.add; }
pub overload multiply { Int.multiply; Nat.multiply; Rat.multiply; }
pub overload same { Int.same; Nat.same; Rat.same; Str.same; Scalar.same; }

prefix:70 "-" = overload { Int.negate; Rat.negate; };
infixl:70 "*" = multiply;
infixl:70 "/" = overload { Int.divide; Rat.divide; };
infixl:70 "%" = Int.remainder;
infixl:60 "+" = add;
infixl:60 "-" = overload { Int.subtract; Rat.subtract; };
infix:50 "==" = same;
infix:50 "!=" = overload {
    (x: Int, y: Int) => if Int.same(x, y) { false } else { true };
    (x: Nat, y: Nat) => if Nat.same(x, y) { false } else { true };
    (x: Rat, y: Rat) => if Rat.same(x, y) { false } else { true };
    (x: Str, y: Str) => if Str.same(x, y) { false } else { true };
    (x: Scalar, y: Scalar) => if Scalar.same(x, y) { false } else { true };
};
infix:50 "<" = overload { Int.lt; Nat.lt; Rat.lt; Scalar.lt; };
infix:50 ">" = overload { Int.gt; Nat.gt; Rat.gt; Scalar.gt; };
infix:50 "<=" = overload { Int.le; Nat.le; Rat.le; Scalar.le; };
infix:50 ">=" = overload { Int.ge; Nat.ge; Rat.ge; Scalar.ge; };
