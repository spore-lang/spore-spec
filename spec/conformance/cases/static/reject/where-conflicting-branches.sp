type K { cases { Left; Right; } }
type X where X: K.Left, X: K.Right;
