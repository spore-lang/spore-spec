axiom static first: (1 == 1);
axiom static second: (1 == 1);
type Evidence { pub field proof: (1 == 1); }
static left: Evidence = Evidence { proof: first };
static right: Evidence = Evidence { proof: second };
static same: (left ~= right) = builtin.path.refl;
