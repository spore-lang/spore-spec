type UserType {
    pub field score: Int;
    match = score > 0;
}
type Session {
    pub field user: UserType;
    match = user;
}

fn access(s: Session) -> Int { if s { 1 } else { 0 } }
static accepted: Int = access(Session { user: UserType { score: 3 } });
static denied: Int = access(Session { user: UserType { score: 0 } });
