type Message { pub field id: Int; cases { Text { pub field text: Str; } Binary { pub field data: Str; } Ping; } }
type Extended :> Message {
    pub field id: Int;
    cases {
        Text :> Message.Text { pub field text: Str; }
        Binary :> Message.Binary { pub field data: Str; }
        Ping :> Message.Ping;
        Ack;
    }
}
static value: Extended = Message.Text { id: 1, text: "hello" };
