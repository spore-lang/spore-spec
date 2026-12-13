effect Notify { fn send(erased n: Int) -> Unit; }
static bad = handle { perform Notify.send(42) } with {
    on Notify.send(42) => ()
};
