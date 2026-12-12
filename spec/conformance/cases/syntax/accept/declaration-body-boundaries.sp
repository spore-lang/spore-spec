type Empty: Type {}
type Child <: Parent {}

fn f() -> (if p { A } else { B }) { () }
