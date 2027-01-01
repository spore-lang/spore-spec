module sealed {
    fn hidden(n: Int) -> Int { 17 }
    open fn retain(x: Int) -> Int { x }
    pub open fn left(n: Int) -> Int { hidden(n) }
    pub open fn right(n: Int) -> Int { let x = hidden(n); retain(x) }
}

fn proof(n: Int) -> (sealed.left(n) ~= sealed.right(n)) {
    refl(sealed.right(n))
}
