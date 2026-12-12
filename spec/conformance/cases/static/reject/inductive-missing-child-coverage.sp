type Message { pub field id: Int; cases { case Text { pub field text: Str; } case Binary { pub field data: Str; } case Ping; } }
type Wrong <: Message { cases { case Unmapped; } }
