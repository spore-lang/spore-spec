type Empty: Base {}
type Child <: Parent {}

fn f() -> (if p { A } else { B }) { () }
