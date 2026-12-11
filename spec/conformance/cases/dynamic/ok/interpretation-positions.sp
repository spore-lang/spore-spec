type Offset {
    pub field amount: Int;
    as Type@<0> = Int;
    as (Int -> Int) = x => self.amount + x;
    as Int = self.amount;
}

static shift = Offset { amount: 20 };
static input: shift = 2;
static projection: Int = shift;
static output: Int = shift(shift(input));
