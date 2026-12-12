type K { cases { case Left; case Right; } }
type X where X: K.Left, X: K.Right;
