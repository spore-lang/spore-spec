type Packet { field source: Str; cases { case Data { cases { case Single { field value: Int; } } } } } static wrong = Packet.Data { source: "s" };
