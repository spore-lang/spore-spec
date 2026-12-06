type Message { pub field id: Int; cases { pub case Text { pub field text: Str; } pub case Binary { pub field data: Str; } pub case Ping; } }
type Tagged <: Message.Ping { pub field tag: Str; }
 fn keep[T <: Message](x: T) -> T { x } static value = keep[Tagged](Tagged { id: 1, tag: "tag" });
