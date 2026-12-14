fn loop() -[Diverge]-> Int { loop() }
fn fake() -> Int { handle loop() { Diverge.stop() => k => k(1) } }
