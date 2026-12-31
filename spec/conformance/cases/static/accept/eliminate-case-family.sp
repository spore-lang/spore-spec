type Packet {
    cases {
        Empty;
        Put {
            pub field T: Type@<0>;
            pub field value: T;
        }
    }
}

fn@<u> fold[C: Packet -> Type@<u>](
    p: Packet, d: C(Packet.Empty {}),
    k: (T: Type@<0>, x: T) -> C(Packet.Put { T: T, value: x }),
) -> C(p) {
    match p {
        Packet.Empty {} => d,
        Packet.Put { value: let x, T: let A } => k(A, x),
    }
}
