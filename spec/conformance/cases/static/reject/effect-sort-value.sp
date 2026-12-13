fn leak[E: Effects](f: () -[E]-> Int) -[E]-> Int {
    let row = E;
    f()
}
