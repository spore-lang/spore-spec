type Left { pub field value: Int; }
type Right { pub field value: Bool; }
type F { pub static left: Left = Left { value: 1 }; }
F.left: Right;
