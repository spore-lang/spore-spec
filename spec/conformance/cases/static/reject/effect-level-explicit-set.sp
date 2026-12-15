fn relay[E: EffectSet@<0>](f: () -[E]-> Unit) -[E]-> Unit { f() }
