type Choice { cases { pub case Some { pub field value: Int; } pub case None; } } static PositiveSome = Choice.Some when self.value > 0;
