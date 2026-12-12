type Message { pub field id: Int; cases { case Text { pub field text: Str; } case Binary { pub field data: Str; } case Ping; } }
type Wrong :> Message {
    field id: Int;
    cases {
        case Text :> Message.Text { field text: Str; }
        case Ping :> Message.Ping;
    }
}
