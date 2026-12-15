effect Ask[A: Type] { fn get() -> A; }
fn apply[E: EffectSet](f: () -[E]-> Int) -[E]-> Int { f() }
fn@<u> relay[A: Type@<u>, E: EffectSet](f: () -[E]-> A) -[E]-> A { f() }
fn read() -[Ask[Int]]-> Int { Ask[Int].get() }
fn small() -[Ask[Int]]-> Int { apply[Ask[Int]](read) }
fn large() -[Ask[Int]]-> Type@<0> {
    relay@<1>[Type@<0>, Ask[Int]](() => { read(); Int })
}
type Box[E: EffectSet] { field run: () -[E]-> Int; }
static CallbackBox = Box[Ask[Int]];
