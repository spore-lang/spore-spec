effect Log { fn pair(x: Int, y: Int) -> Int; }
fn write(x: Int, y: Int) -[Log]-> Int { perform Log.pair(x, y) }
infixl:60 "++" = write;
fn pure() -> Int { 1 ++ 2 }
