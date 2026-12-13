type Left { pub field value: Int; }
type Right { pub field value: Int; }
type F {
    pub static left: Left = Left { value: 1 };
    pub static right: Right = Right { value: F.left.value };
}
F.left: Left;
F.right: Right;
