fn@<u> run[A: Type@<u>, E: EffectSet](f: () -[E]-> A) -[E]-> A { f() }
fn read() -[io.Tag@<1>[Type@<0>]]-> Int {
    io.Tag@<1>[Type@<0>].get[42]()
}
