effect Ask { fn get() -> Int; }
static bad = handle Ask.get() {
    Ask.get() => k => {
        let f = k;
        f(42)
    }
};
