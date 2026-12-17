fn loop() ~> Empty { loop() }
static contradiction: Empty = loop();
