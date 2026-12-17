fn bad[erased p: Purity](f: () -[p]-> Int) -[p]-> Int { f() }
