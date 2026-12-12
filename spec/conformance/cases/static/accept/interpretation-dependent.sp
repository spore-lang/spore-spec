type Function {
    pub field Domain: Type@<0>;
    pub field Codomain: Type@<0>;
    pub field apply: Domain -> Codomain;
    as (self.Domain -> self.Codomain) = self.apply;
}
fn run(f: Function, g: Function, x: f.Domain, y: g.Domain) -> (: f.Codomain, : g.Codomain) {
    (f(x), g(y))
}
