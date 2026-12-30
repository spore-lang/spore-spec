static half_id: (0.5 ~= Rat.of_pair(1, 2)) = refl(0.5);
static sum_id: ((0.1 + 0.2) ~= 0.3) = refl(0.3);

fn safe_div(x: Rat, y: Rat.NonZero) -> Rat { x / y }
static ratio: Rat = safe_div(3.0, 2.0);
static non_zero: Rat.NonZero = 0.25;

fn path_rat(x: Rat) -> (x ~~ x) { Path.refl(x) }
