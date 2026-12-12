type Message { pub field id: Int; cases { case Text { pub field text: Str; } case Binary { pub field data: Str; } case Ping; } }
type Tagged <: Message.Ping { pub field tag: Str; }
 fn keep[T <: Message](x: T) -> T { x } static value = keep[Tagged](Tagged { id: 1, tag: "tag" });
