type Base;
type Child <: Base;

static View = Base;
fn probe(value: View) -> Bool { match value { Child {} => true, _ => false } }
fn indirect(value: Base) -> Bool { probe(value) }
