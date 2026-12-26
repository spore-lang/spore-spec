type Key;
type Other;
type Index[k: Key];
static k = Other {};
type Choice { cases { Item[T <: Key]; } }
fn pick(k: Key) -> Int { let tag = Index[k]; 2 }
static choose = (k: Key) => { let tag = Index[k]; 2 };
static valid = Choice.Item[Key];
