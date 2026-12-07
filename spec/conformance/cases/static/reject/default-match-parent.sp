type Status { pub field code: Int; match 0 = self.code; }
type Child <: Status;
fn test(child: Child) -> Int { if child { 1 } else { 0 } }
