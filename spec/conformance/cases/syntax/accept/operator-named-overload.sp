pub overload sum { Int.add; Nat.plus; }
infixl:60 "+" = sum;
static value = sum(1, 2);
