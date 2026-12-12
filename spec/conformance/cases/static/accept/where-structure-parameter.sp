type Named { pub field name: Str; }
type Described <: Named { pub field description: Str; }
type User {
    pub static profile: Described = Described { name: "User", description: "profile" };
}
type Label[m: Named] { pub field name: Str = m.name; }
type Wrapper[m] where m: Described {
    pub field label: Label[m];
}
static label = Label[User.profile] {};
