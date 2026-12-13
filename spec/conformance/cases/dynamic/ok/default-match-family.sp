type Reply {
    cases {
        case Sent {
            cases {
                case Code { pub field n: Int; }
                case Pending;
            }
        }
        case Failed;
    }
    match Reply.Sent.Code { n: 0 };
}

fn root(x: Reply) -> Int { if x { 1 } else { 0 } }
fn sent(x: Reply.Sent) -> Int { if x { 1 } else { 0 } }
fn code(x: Reply.Sent.Code) -> Int { if x { 1 } else { 0 } }
fn pending(x: Reply.Sent.Pending) -> Int { if x { 1 } else { 0 } }
fn failed(x: Reply.Failed) -> Int { if x { 1 } else { 0 } }
static zero = Reply.Sent.Code { n: 0 };
static nonzero = Reply.Sent.Code { n: 9 };
static at_root = root(zero);
static at_sent = sent(zero);
static at_code = code(zero);
static other_code = code(nonzero);
static waiting = pending(Reply.Sent.Pending {});
static failure = failed(Reply.Failed {});
