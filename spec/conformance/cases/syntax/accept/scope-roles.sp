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
        case Some {
            field value: Int;
            method get() { let result = self.value; result }
        }
    }
}
impl Choice.Some <: values.Box {
    method get() { let result = self.value; result }
};
fn local_scope() {
    let Alias = Int;
    let pair = (1, 2);
    let (let left, let right) = pair;
    let value: Alias = { let inner = left + right; inner };
    value
}
static next = values.Box.make();
