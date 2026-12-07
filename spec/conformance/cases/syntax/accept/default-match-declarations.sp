type Switch {
    cases { pub case Off; pub case On; }
    match Switch.On {};
}
type Status { pub field code: Int; match 0 = self.code; }
type UserType { pub field score: Int; match = self.score > 0; }
