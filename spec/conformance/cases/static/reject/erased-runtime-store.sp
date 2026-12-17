fn store(erased secret: Int, cell: Ref[Int]) ~> Unit { Ref.set(cell, secret) }
