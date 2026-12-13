effect SendType { fn send(T: Type@<0>) -> Unit; }
static small: Type@<0> = () -[SendType]-> Unit;
