type Switch {
    cases { case Off; case On; }
    match Switch.On {};
}
type Status { pub field code: Int; match 0 = code; }
type UserType { pub field score: Int; match = score > 0; }
