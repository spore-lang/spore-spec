type Schema { as type = Int; }
static description = Schema {};
static Target: Type@<0> = description;
static answer: Target = 42;
static Family = Refined[Schema, s => s];
static entry: Family = Family { value: description, valid: answer };
