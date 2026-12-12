type Offset {
    pub field amount: Int;
    as type = Int;
    as fn: (Int -> Int) = x => self.amount + x;
}

static shift = Offset { amount: 20 };
static input: shift = 2;
static projection: Int = shift.amount;
static output: Int = shift(shift(input));
