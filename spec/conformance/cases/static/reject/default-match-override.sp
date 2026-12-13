type Verdict {
    cases {
        case Ok;
        case Err {
            pub field code: Int;
            match Verdict.Err { code: 0 };
        }
    }
    match Verdict.Ok {};
}
