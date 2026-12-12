type Tagged[b: Bool] { pub field value: Bool; }

fn payload[b: Bool](x: Tagged[b]) -> Bool { x.value }
fn index[b: Bool](x: Tagged[b]) -> Bool { b }

fn demo(flag: Bool) -> Bool {
    let x = Tagged[flag] { value: false };
    index(x)
}
fn apply(f: [b: Bool] -> Tagged[b] -> Bool, flag: Bool) -> Bool {
    f(Tagged[flag] { value: false })
}

static enabled = demo(true);
static disabled = demo(false);
static from_field = apply(payload, true);
static from_index = apply(index, true);
