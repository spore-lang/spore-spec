type Message { pub field id: Int; cases { Text { pub field text: Str; } Binary { pub field data: Str; } Ping; } }
type Narrow <: Message {
    pub field text: Str;
    cases {
        Text <: Message.Text;
        Binary <: Message.Binary;
    }
}
static value: Message = Narrow.Binary { id: 1, text: "label", data: "bytes" };
