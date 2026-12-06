type Open { pub type A <: Open;
 pub type B <: Open;
 } fn tag(value: Open) -> Int { match value { Open.A {} => 1, Open.B {} => 2, _ => 0 } }
