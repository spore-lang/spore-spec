effect Ask { fn get() -> Int; }
static bad = handle Ask.get() {
    Ask.get() => k => k(1),
    0 => 100,
};
