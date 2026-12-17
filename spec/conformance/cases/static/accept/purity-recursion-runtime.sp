fn loop() ~> Empty { loop() }
fn countdown(n: Int) ~> Int {
    if n <= 0 { 0 } else { countdown(n - 1) }
}
