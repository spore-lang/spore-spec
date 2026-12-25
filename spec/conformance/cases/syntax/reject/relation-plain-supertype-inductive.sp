type Message { pub field id: Int; cases { Text { pub field text: Str; } Binary { pub field data: Str; } Ping; } }
type Identified :> Message { field id: Int; }
