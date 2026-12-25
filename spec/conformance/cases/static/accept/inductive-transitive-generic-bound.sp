type Message { pub field id: Int; cases { Text { pub field text: Str; } Binary { pub field data: Str; } Ping; } }
type Tagged <: Message.Ping { pub field tag: Str; }
 fn keep[T <: Message](x: T) -> T { x } static value = keep[Tagged](Tagged { id: 1, tag: "tag" });
