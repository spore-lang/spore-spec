type Choice {
    cases {
        case;
        cases { pub field case: Int; }
    }
}

fn case(cases: Choice) -> Int {
    match cases {
        Choice.case {} => 0,
        Choice.cases { case: let n } => n,
    }
}

static first = case(Choice.case {});
static second = case(Choice.cases { case: 42 });
