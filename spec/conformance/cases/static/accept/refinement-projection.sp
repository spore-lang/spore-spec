static Slash = Int when (47 = self);
fn plain(x: Slash) -> Int { x }
fn via_bound[T <: Int](x: T) -> Int { x }
fn bounded(x: Slash) -> Int { via_bound[Slash](x) }

static Payload = Refined[Int, x => Int];
static Tagged = Payload when self.valid == 7;
fn outer(x: Tagged) -> Int { x }
fn inner(x: Tagged) -> Payload { x }
fn tag(x: Tagged) -> Int { inner(x).valid }
