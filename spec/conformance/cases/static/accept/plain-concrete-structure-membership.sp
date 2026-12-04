type Named { field name: Str; } type User: Named { pub static name: Str = "User"; static extra: Int = 1; field id: Int; } static value: Named = User;
