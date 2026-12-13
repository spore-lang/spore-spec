fn bad[erased E: Effects](f: () -[E]-> Int) -[E]-> Int { f() }
