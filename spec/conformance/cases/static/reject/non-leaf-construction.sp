type Packet { field source: Str; cases { Data { cases { Single { field value: Int; } } } } } static wrong = Packet.Data { source: "s" };
