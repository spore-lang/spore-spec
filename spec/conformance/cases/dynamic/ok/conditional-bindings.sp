type Choice { cases { Some { pub field value: Int; } None; } }
fn read(value: Choice) -> Int {
    match value {
        Choice.Some { value: let x } when x > 0 => x,
        _ => 0,
    }
}
static found: Int = read(Choice.Some { value: 7 });
static absent: Int = read(Choice.None {});
static negative: Int = read(Choice.Some { value: -1 });
