fn wrap[A: Type](x: A) ~> Ref[A] { Ref.new(x) }
fn bad() ~> Ref[Int -> Int] { wrap(x => x) }
