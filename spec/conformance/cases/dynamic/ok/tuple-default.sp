type Status {
    pub field code: Int;
    match Status { code: 0 };
}
fn check(p: (: Bool, : (: Status, : Bool))) -> Int {
    if p { 1 } else { 0 }
}
static yes = check((true, (Status { code: 0 }, true)));
static no = check((true, (Status { code: 1 }, true)));
static empty = if () { 1 } else { 0 };
static single = if (false,) { 1 } else { 0 };
