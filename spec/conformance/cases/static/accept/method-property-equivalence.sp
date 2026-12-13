type Offset {
    pub field amount: Int;
    pub property add: (x: Int) -> Int = (x: Int) => self.amount + x;
    pub method shift(x: Int) -> Int { self.amount + x }
    pub method forward(x: Int) -> Int = self.add;
}

fn same_function(o: Offset) -> (o.add ~= o.shift) { refl(o.add) }
fn same_forward(o: Offset) -> (o.add ~= o.forward) { refl(o.add) }
