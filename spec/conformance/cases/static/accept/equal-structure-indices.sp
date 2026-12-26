type Label { pub field n: Int; }
type Rich <: Label;
type Values {
    pub static x: Label = Label { n: 1 };
    pub static y: Rich = Rich { n: 1 };
}
type Need[m: Label];
type Pair[m: Label, T] where T <: Need[m];
static pair = Pair[Values.x, Need[Values.y]];
