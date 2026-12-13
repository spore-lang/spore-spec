type Choice {
    cases { case Left { as type: Type@<0> = Int; } }
    pub field carrier: Type@<0>;
    pub field apply: carrier -> carrier;
    as type = carrier;
    as fn = apply;
}
type Increment { as fn: Int -> Int = x => x + 1; }
