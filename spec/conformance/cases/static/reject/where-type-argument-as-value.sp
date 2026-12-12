type Named { pub field name: Str; }
type Token { pub static label: Named = Named { name: "token" }; }
type Box[m] where m: Named;
static wrong = Box[Token];
