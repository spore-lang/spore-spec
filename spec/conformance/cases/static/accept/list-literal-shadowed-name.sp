import builtin;

type List;
static values = ["run"];
static canonical: builtin.List[Str] = values;
static item: builtin.List[Str] = builtin.List[Str].Item { value: "run", rest: [] };
static same: (canonical ~= item) = refl[builtin.List[Str], item];
