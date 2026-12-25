type Box[A] { cases { Pack { field value: A; } } } static wrong = Box[Int].Pack(1);
