effect Notify { fn send(erased n: Int) -> Unit; }
static bad = handle { Notify.send(42) } {
    Notify.send(let n) => _ => n,
    _ => 0
};
