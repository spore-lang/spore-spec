fn loop() -[Diverge]-> Int { loop() }
fn fake() -> Int { handle { loop() } with { on Diverge.stop() => 1 } }
