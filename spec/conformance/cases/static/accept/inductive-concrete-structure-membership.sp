type Named { pub field name: Str; }
type Token {
    pub static label: Named = Named { name: "Token" };
    cases { case Word { field text: Str; } case End; }
}
static value: Named = Token.label;
