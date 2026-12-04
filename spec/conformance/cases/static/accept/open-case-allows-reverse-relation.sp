type Added { pub field value: Int; } type Open { pub type Known ;
impl Known <: Open; }
impl Open :> Added; static addition: Open = Added { value: 1 };
