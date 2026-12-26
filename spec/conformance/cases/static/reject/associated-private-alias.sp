type T { fn hidden() -> Int { 1 } }
static Alias = T;
static rejected = Alias.hidden();
