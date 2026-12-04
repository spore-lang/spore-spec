pub type@<u> Packet[A: Type@<u>] {
    field source: Str;
    cases { pub case Closed; }
    type Helper;
    cases {
        pub case Data {
            field sequence: Nat;
            cases { pub case Single { field payload: A; } }
        }
    }
}
type Empty { cases {} }
static sealed = 1; static case_value = 2; static inductive_value = 3; static cases_value = 4;
