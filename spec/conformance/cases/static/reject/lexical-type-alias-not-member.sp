module types {
    pub fn make() -> Int {
        let Alias = Int;
        let value: Alias = 1;
        value
    }
}
static wrong: types.Alias = 1;
