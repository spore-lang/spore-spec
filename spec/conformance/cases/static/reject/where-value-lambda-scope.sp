type Key;
type Other;
type Index[k: Key];
static k = Key {};
static pick = (k: Other) => { let tag = Index[k]; 2 };
