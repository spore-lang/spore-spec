type Open { pub type Known <: Open;
 } type Added <: Open { pub field value: Int; }
 static addition: Open = Added { value: 1 };
