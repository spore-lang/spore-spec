type Box[A] { cases { case Pack { field value: A; } } } static wrong = Box[Int].Pack(1);
