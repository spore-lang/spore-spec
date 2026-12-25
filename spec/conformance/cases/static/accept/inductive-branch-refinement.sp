type Choice { cases { Some { pub field value: Int; } None; } } static PositiveSome = Choice.Some when self.value > 0;
