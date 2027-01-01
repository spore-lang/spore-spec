fn bad() ~> Ref[Option[Int -> Int]] { Ref.new[Option[Int -> Int]](Option[Int -> Int].None {}) }
