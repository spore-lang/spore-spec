type Named { pub field name: Str; }
type Token {
    pub static label: Named = Named { name: "Token" };
    cases { Word { field text: Str; } End; }
}
static value: Named = Token.label;
