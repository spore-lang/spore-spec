type Family {
    match Family.Group.Leaf {};
    cases {
        Group { cases { Leaf { match _; } } }
    }
}
