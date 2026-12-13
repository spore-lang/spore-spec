type Loop {
    method apply(x: Int) -> Int { self(x) }
    as fn = apply;
}
