type Message { pub field id: Int; cases { pub case Text { pub field text: Str; } pub case Binary { pub field data: Str; } pub case Ping; } }
type Extended { pub field id: Int; cases { pub case Text { pub field text: Str; } pub case Binary { pub field data: Str; } pub case Ping ; pub case Ack; }
impl Text :> Message.Text;
impl Binary :> Message.Binary;
impl Ping :> Message.Ping; }
impl Extended :> Message; static value: Extended = Message.Text { id: 1, text: "hello" };
