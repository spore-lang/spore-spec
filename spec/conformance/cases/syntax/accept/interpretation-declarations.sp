type Choice {
    cases { case Left { as type: Type@<0> = Int; } }
    pub field carrier: Type@<0>;
    pub field apply: carrier -> carrier;
    as type = self.carrier;
    as fn = self.apply;
}
type Increment { as fn: Int -> Int = x => x + 1; }
