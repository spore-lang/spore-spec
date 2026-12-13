type Reader { pub field read: () -> Int; }
fn respects[left: Reader, right: Reader](same: left ~= right) -> (left.read() ~= right.read()) {
    congr_arg((value: Reader) => value.read(), same)
}
