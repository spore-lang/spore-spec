type Message { pub field id: Int; cases { pub case Text { pub field text: Str; } pub case Binary { pub field data: Str; } pub case Ping; } }
type Extended :> Message {
    pub field id: Int;
    cases {
        pub case Text :> Message.Text { pub field text: Str; }
        pub case Binary :> Message.Binary { pub field data: Str; }
        pub case Ping :> Message.Ping;
        pub case Ack;
    }
}
static value: Extended = Message.Text { id: 1, text: "hello" };
