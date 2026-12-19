# Normative preloaded overload sets and operator declarations for Spore's concrete syntax.
# Concrete standard library implementations live outside this specification repository.

pub overload add { Int.add; Nat.plus; }
pub overload multiply { Int.multiply; Nat.multiply; }
pub overload same { Int.same; Nat.same; Str.same; }

prefix:70 "-" = Int.negate;
infixl:70 "*" = multiply;
infixl:70 "/" = Int.divide;
infixl:70 "%" = Int.remainder;
infixl:60 "+" = add;
infixl:60 "-" = Int.subtract;
infix:50 "==" = same;
infix:50 "!=" = overload {
    (x: Int, y: Int) => if Int.same(x, y) { false } else { true };
    (x: Nat, y: Nat) => if Nat.same(x, y) { false } else { true };
    (x: Str, y: Str) => if Str.same(x, y) { false } else { true };
};
infix:50 "<" = overload { Int.lt; Nat.lt; };
infix:50 ">" = overload { Int.gt; Nat.gt; };
infix:50 "<=" = overload { Int.le; Nat.le; };
infix:50 ">=" = overload { Int.ge; Nat.ge; };
