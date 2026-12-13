fn@<u> run[E: Effects@<u>](f: () -[E]-> Int) -[E]-> Int { f() }
fn read() -[io.State@<0>[Int]]-> Int {
    perform io.State@<0>[Int].get@<1>[Int]()
}
