type Message { pub field id: Int; cases { case Text { pub field text: Str; } case Binary { pub field data: Str; } case Ping; } }
type Narrow <: Message {
    pub field text: Str;
    cases {
        case Text <: Message.Text;
        case Binary <: Message.Binary;
    }
}
static value: Message = Narrow.Binary { id: 1, text: "label", data: "bytes" };
