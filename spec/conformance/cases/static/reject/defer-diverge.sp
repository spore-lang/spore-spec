fn loop() -[Diverge]-> Unit { loop() }
fn bad() -[Diverge]-> Unit { defer loop(); }
