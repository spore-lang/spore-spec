type Message { pub field id: Int; cases { case Text { pub field text: Str; } case Binary { pub field data: Str; } case Ping; } }
type Extended :> Message {
    pub field id: Int;
    cases {
        case Text :> Message.Text { pub field text: Str; }
        case Binary :> Message.Binary { pub field data: Str; }
        case Ping :> Message.Ping;
        case Ack;
    }
}
static value: Extended = Message.Text { id: 1, text: "hello" };
