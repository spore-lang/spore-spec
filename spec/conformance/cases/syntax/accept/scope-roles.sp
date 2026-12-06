module values {
    static base: Int = { let seed = 1; seed };
    type Box {
        field value: Int = { let seed = base; seed };
        method get() -> Int { let result = self.value; result }
        module helpers {
            static amount = 2;
            type Unit;
        }
        fn make() -> Box {
            let value = helpers.amount;
            Box { value: value }
        }
    }
}
type Choice {
    cases {
        case Some <: values.Box;
        case Extra {
            field label: Str;
            method read() -> Str { self.label }
        }
    }
}
fn local_scope() {
    let Alias = Int;
    let pair = (1, 2);
    let (let left, let right) = pair;
    let value: Alias = { let inner = left + right; inner };
    value
}
static next = values.Box.make();
