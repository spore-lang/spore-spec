pub type@<u> Packet[A: Type@<u>] {
    field source: Str;
    cases { case Closed; }
    type Helper;
    cases {
        case Data {
            field sequence: Nat;
            cases { case Single { field payload: A; } }
        }
    }
}
type Empty { cases {} }
static sealed = 1; static case_value = 2; static inductive_value = 3; static cases_value = 4;
