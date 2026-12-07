type Box { pub field entry: (: Int, : Int); }
static Wrong = Box when (Box { entry: (0, let n) } = self);
