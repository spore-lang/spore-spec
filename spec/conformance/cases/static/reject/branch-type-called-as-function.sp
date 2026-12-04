type Box[A] { cases { pub case Pack { field value: A; } } } static wrong = Box[Int].Pack(1);
