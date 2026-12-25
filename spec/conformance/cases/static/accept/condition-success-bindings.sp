type Choice { cases { Some { pub field value: Int; } None; } }
fn read(value: Choice) -> Int {
    if Choice.Some { value: let x } = value {
        if x > 0 { x } else { 0 }
    } else { 0 }
}
