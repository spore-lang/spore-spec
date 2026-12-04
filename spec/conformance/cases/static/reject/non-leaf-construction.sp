type Packet { field source: Str; cases { pub case Data { cases { pub case Single { field value: Int; } } } } } static wrong = Packet.Data { source: "s" };
