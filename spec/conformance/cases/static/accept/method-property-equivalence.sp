type Offset {
    pub field amount: Int;
    pub property add: (x: Int) -> Int = (x: Int) => self.amount + x;
    pub method shift(x: Int) -> Int { self.amount + x }
}

fn same_function(o: Offset) -> (o.add ~= o.shift) { refl(o.add) }
