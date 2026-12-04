type Message { pub field id: Int; cases { pub case Text { pub field text: Str; } pub case Binary { pub field data: Str; } pub case Ping; } }
type Wrong { cases { case Unmapped; } }
impl Wrong <: Message;
