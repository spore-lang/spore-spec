fn on(b: Bool.True) -> Int { if b { 1 } else { 0 } }
fn off(b: Bool.False) -> Int { if b { 1 } else { 0 } }
static yes = on(Bool.True {});
static no = off(Bool.False {});
