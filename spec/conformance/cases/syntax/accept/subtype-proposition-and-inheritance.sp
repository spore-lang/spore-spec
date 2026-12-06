type Parent { field value: Int; } type Child <: Parent { field tag: Str; }
 type Evidence[S,T] { field relation: () -> (S <: T); }
