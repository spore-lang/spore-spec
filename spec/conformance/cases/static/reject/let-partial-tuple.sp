static Left = (: Bool, : Bool) when self.0;
fn unpack(x: Left) -> Int {
    let (Bool.True {}, Bool.True {}) = x;
    1
}
