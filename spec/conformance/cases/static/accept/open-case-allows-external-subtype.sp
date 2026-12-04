type Open { pub type Known ;
impl Known <: Open; } type Added { pub field value: Int; }
impl Added <: Open; static addition: Open = Added { value: 1 };
