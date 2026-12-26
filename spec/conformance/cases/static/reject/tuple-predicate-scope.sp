type Box { pub field value: Int; }
static Positive = Box when (Box { value: let n } = self, n > 0);
