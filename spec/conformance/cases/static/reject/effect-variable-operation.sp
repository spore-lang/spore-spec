fn bad[E: EffectSet](f: () -[E]-> Int) -[E]-> Int { perform E.get() }
