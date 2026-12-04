type Choice { cases { pub case Some { pub field value: Int; } pub case None; } } fn read(value: Choice) -> Int { if Choice.Some { value: let x } = value, x > 0 { x } else { 0 } }
