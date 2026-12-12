type Choice { cases { case Some { pub field value: Int; } case None; } } static PositiveSome = Choice.Some when self.value > 0;
