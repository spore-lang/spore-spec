type Consumer[A: Type] { pub field run: A -> Int; }
type Wrapper[A: Type] { pub field data: Consumer[A]; }
type Bad { pub field nested: Wrapper[Bad]; }
