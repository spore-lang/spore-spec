type Outer { type Inner { pub fn identity[T <: Inner](value: T) -> T { value } } }
