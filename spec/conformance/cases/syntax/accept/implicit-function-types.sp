static id: [A] -> (a: A) -> A = a => a;
static typed_id: [A: Type] -> (a: A) -> A = [A] => (a: A) => a;
static bounded: [T <: Base] -> (x: T) -> T = [T <: Base] => x => x;
