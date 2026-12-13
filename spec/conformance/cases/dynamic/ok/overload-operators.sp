type Vector { pub field x: Int; pub field y: Int; }
fn stretch(v: Vector, k: Int) -> Vector {
    Vector { x: v.x * k, y: v.y * k }
}
fn dot(u: Vector, v: Vector) -> Int { u.x * v.x + u.y * v.y }

overload mul {
    Int.multiply;
    Nat.multiply;
    stretch;
    (k: Int, v: Vector) => stretch(v, k);
    dot;
}
infixl:70 "*" = mul;

static v = Vector { x: 2, y: 3 };
static right = mul(v, 4).x;
static left = mul(4, v).y;
static inner = mul(v, v);
static scalar = mul(2, 3);
static via_right = (v * 4).x;
static via_left = (4 * v).y;
static via_inner = v * v;
static via_scalar = 2 * 3;
