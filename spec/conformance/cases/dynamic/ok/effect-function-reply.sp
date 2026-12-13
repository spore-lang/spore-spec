effect Factory { fn create() -> (Int -> Int); }
static answer: Int = handle Factory.create()(41) {
    Factory.create() => k => k(x => x + 1)
};
