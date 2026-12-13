fn leak[E: EffectSet](f: () -[E]-> Int) -[E]-> Int {
    let row = E;
    f()
}
