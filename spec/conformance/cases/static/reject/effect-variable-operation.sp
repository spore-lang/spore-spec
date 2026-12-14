fn bad[E: EffectSet](f: () -[E]-> Int) -[E]-> Int { E.get() }
