static Byte = Int when byte_range(self);
static Slash = Byte when (47 = self);
static NonEmpty = List[Int] when (List[Int].Item { value: _, rest: _ } = self);
static Good = Ordering when (Ordering.Greater {} = self);
fn slash() -> Int when (47 = self) { 47 }
static code: Int when (47 = self) = 47;
static ready: Int when Flag.On {} = 47;
