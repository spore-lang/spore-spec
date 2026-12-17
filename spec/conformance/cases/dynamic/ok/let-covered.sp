static Both = (: Bool, : Bool) when self;
fn unpack(x: Both) -> Int {
    let (Bool.True {}, Bool.True {}) = x;
    1
}
static hit = unpack((true, true));

static NonEmpty = List[Int] when (List[Int].Item { ... } = self);
fn head(xs: NonEmpty) -> Int {
    let List[Int].Item { value: let n, ... } = xs;
    n
}
static first = head([7, 9]);
