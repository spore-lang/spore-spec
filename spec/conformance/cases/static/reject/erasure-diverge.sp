fn loop() ~> Int { loop() }
fn ignore(x: Int) -> Int { 0 }
fn hidden() -> Int { ignore(loop()) }
