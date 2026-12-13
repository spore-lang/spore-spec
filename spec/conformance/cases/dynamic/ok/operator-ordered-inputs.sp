type Vector { pub field x: Int; pub field y: Int; }
fn stretch(v: Vector, k: Int) -> Vector {
    Vector { x: v.x * k, y: v.y * k }
}
fn dot(u: Vector, v: Vector) -> Int { u.x * v.x + u.y * v.y }

infixl:70 "*" = overload {
    Int.multiply;
    stretch;
    (k: Int, v: Vector) => stretch(v, k);
    dot;
};

static v = Vector { x: 2, y: 3 };
static right = (v * 4).x;
static left = (4 * v).y;
static inner = v * v;
static scalar = 2 * 3;
