fn F(tag: Bool) -> Type@<0> { if tag { Int } else { Unit } }

fn read(p: (tag: Bool, : F(tag))) -> Int {
    match p {
        (Bool.True {}, 7) => 1,
        (Bool.True {}, let value) => value,
        (Bool.False {}, ()) => 0,
    }
}
