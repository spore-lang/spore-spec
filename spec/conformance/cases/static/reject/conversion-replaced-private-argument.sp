module sealed {
    fn hidden(n: Int) -> Int { n }
    open fn retain(x: Int) -> Int { x }
    pub open fn left(n: Int) -> Int { let x = hidden(0); retain(x) }
    pub open fn right(n: Int) -> Int { hidden(n) }
}

fn proof(n: Int) -> (sealed.left(n) ~= sealed.right(n)) {
    refl(sealed.right(n))
}
