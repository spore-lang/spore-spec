type Switch {
    cases { case Off; case On; }
    match Switch.On {};
}
type Status { pub field code: Int; match Status { code: 0 }; }
type Gate { pub field state: Switch; match Gate { state: Switch.On {} }; }
