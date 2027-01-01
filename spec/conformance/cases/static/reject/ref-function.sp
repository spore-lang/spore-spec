fn bad() ~> Ref[Int -> Int] { Ref.new(x => x) }
