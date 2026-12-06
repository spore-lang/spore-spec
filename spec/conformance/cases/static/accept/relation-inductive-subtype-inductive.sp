type Message { pub field id: Int; cases { pub case Text { pub field text: Str; } pub case Binary { pub field data: Str; } pub case Ping; } }
type Narrow <: Message {
    pub field text: Str;
    cases {
        pub case Text <: Message.Text;
        pub case Binary <: Message.Binary;
    }
}
static value: Message = Narrow.Binary { id: 1, text: "label", data: "bytes" };
