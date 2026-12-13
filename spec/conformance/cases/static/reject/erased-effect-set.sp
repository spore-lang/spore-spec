fn bad[erased E: EffectSet](f: () -[E]-> Int) -[E]-> Int { f() }
