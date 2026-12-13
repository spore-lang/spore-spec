static yes: Id[Bool, true, Bool.True {}] = refl[Bool](true);
static no: Id[Bool, false, Bool.False {}] = refl[Bool](false);
static hit: when ((Bool.True {})) = ();
fn miss(h: when ((Bool.False {}))) -> Empty { h }
