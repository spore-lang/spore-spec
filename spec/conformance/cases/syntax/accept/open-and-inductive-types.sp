type Open { pub type Known <: Open; }
type External <: Open { field value: Int; }

pub type@<u> Closed[A: Type@<u>] { cases { pub case Left; pub case Right { field value: A; } } }
type Unit; type Never { cases {} }
static sealed_value = 1;
static sealedness = 2; static sealed = 3; static case_value = 4;
