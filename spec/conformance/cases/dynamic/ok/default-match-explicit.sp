type Status { pub field code: Int; match Status { code: 0 }; }
static s: Status = Status { code: 7 };
static defaulted: Int = if s { 1 } else { 0 };
static explicit: Int = if Status { code: 7 } = s { 1 } else { 0 };
static original: Int = match s { Status { code: let n } => n };
