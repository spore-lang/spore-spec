fn F(b: Bool) -> Type@<0> { if b { Int } else { Unit } }

fn active[A: Type@<0>](p: (a: A, b: Bool, : F(b))) -> Bool {
    match p { (_, Bool.True {}, 7) => true, _ => false }
}

fn read(cell: Ref[Bool]) ~> Bool {
    let b = Ref.get(cell);
    if b { active((1, Ref.get(cell), 7)) } else { false }
}
