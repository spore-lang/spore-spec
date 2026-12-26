type Key;
type Other;
type Index[k: Key];
static k = Key {};
fn pick(k: Other) -> Int { let tag = Index[k]; 2 }
