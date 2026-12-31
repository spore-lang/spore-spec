type Choice {
    cases {
        First {
            pub field T: Type@<0>;
            pub field x: T;
            pub field y: T;
        }
        Second {
            pub field U: Type@<0>;
            pub field T: Type@<0>;
            pub field spare: U;
            pub field value: T;
        }
    }
}

fn Target(c: Choice) -> Type@<0> {
    match c {
        Choice.Second { T: let A, ... } => A,
        Choice.First { T: let B, ... } => B,
    }
}

fn read(c: Choice) -> Target(c) {
    match c {
        Choice.First { x: let v, ... } => v,
        Choice.Second { spare: let v, ... } => v,
    }
}
