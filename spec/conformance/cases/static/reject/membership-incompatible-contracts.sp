type Left { pub field value: Int; }
type Right { pub field value: Bool; }
type F;
F: Left { pub static value: Int = 1; };
F: Right;
