effect Notify { fn send(erased n: Int) -> Unit; }
static bad = handle { Notify.send(42) } {
    Notify.send(42) => k => k(())
};
