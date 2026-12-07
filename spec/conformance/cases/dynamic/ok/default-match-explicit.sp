type Status { pub field code: Int; match 0 = self.code; }
static s: Status = Status { code: 7 };
static defaulted: Int = match s { 1 } else { 0 };
static explicit: Int = if Status { code: 7 } = s { 1 } else { 0 };
static original: Int = match s { Status { code: let n } => n };
