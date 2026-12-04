type Named { field name: Str; } type Token: Named { pub static name: Str = "Token"; cases { case Word { field text: Str; } case End; } } static value: Named = Token;
