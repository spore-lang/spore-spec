static WithPayload = Refined[Int, x => Int];
static a: WithPayload = WithPayload { value: 47, valid: 12 };
static b: WithPayload = WithPayload { value: 47, valid: 99 };
static first: Int = a.valid;
static second: Int = match b { WithPayload { value: _, valid: let n } => n };
