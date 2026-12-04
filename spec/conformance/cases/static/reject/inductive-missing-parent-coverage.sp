type Message { pub field id: Int; cases { pub case Text { pub field text: Str; } pub case Binary { pub field data: Str; } pub case Ping; } }
type Wrong { field id: Int; cases { case Text { field text: Str; } case Ping ; }
impl Text :> Message.Text;
impl Ping :> Message.Ping; }
impl Wrong :> Message;
