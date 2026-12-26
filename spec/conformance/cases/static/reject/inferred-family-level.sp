type Higher[T: Type@<1>, x: T];

static wrong = Higher[_, 1];
