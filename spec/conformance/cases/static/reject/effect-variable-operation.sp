fn bad[E: Effects](f: () -[E]-> Int) -[E]-> Int { perform E.get() }
