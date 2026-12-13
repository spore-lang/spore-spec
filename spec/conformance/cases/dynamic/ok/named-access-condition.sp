type UserType { pub field score: Int; }
type Session { pub field user: UserType; }

fn can_access(s: Session) -> Bool { s.user.score > 0 }
fn authorize(s: Session, h: when (can_access(s))) -> Int { 1 }
fn access(s: Session) -> Int {
    if h: can_access(s) { authorize(s, h) } else { 0 }
}
static accepted: Int = access(Session { user: UserType { score: 3 } });
static denied: Int = access(Session { user: UserType { score: 0 } });
