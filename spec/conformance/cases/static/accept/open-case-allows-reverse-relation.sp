type Added { pub field value: Int; }
type Open :> Added { pub type Known <: Open; }
static addition: Open = Added { value: 1 };
