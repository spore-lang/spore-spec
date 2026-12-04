type Message { pub field id: Int; cases { pub case Text { pub field text: Str; } pub case Binary { pub field data: Str; } pub case Ping; } }
type Narrow { pub field text: Str; cases { pub case Text ; pub case Binary ; }
impl Text <: Message.Text;
impl Binary <: Message.Binary; }
impl Narrow <: Message; static value: Message = Narrow.Binary { id: 1, text: "label", data: "bytes" };
