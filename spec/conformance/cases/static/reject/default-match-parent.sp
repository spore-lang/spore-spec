type Status { pub field code: Int; match Status { code: 0 }; }
type Child <: Status;
fn test(child: Child) -> Int { if child { 1 } else { 0 } }
