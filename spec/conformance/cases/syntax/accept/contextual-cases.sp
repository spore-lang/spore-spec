type Family {
    cases: Type;
    cases {
        case;
        @doc("Nested.") @<u> cases[A: Type@<u>] { cases {} }
    }
}
