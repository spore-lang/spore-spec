fn F(tag: Bool) -> Type@<0> { if tag { Bool } else { Unit } }

type P {
    cases {
        Hit {
            pub field tag: Bool;
            pub field value: F(tag);
        }
    }
}

fn read(p: P) -> Bool {
    match p {
        P.Hit { tag: Bool.True {}, value: Bool.True {} } => true,
        P.Hit { tag: Bool.True {}, value: let v } => v,
        P.Hit { tag: Bool.False {}, value: () } => false,
    }
}

static first = read(P.Hit { tag: true, value: true });
static second = read(P.Hit { tag: true, value: false });
static third = read(P.Hit { tag: false, value: () });
