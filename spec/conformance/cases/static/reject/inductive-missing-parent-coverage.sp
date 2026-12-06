type Message { pub field id: Int; cases { pub case Text { pub field text: Str; } pub case Binary { pub field data: Str; } pub case Ping; } }
type Wrong :> Message {
    field id: Int;
    cases {
        case Text :> Message.Text { field text: Str; }
        case Ping :> Message.Ping;
    }
}
