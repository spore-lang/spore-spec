type Packet {
    cases {
        Empty;
        Put {
            pub field T: Type@<0>;
            pub field value: T;
        }
    }
}

fn Output(p: Packet) -> Type@<0> {
    match p { Packet.Empty {} => Unit, Packet.Put { T: let T, ... } => T }
}

fn read(p: Packet) -> Output(p) {
    match p { Packet.Empty {} => (), Packet.Put { value: let v, ... } => () }
}
