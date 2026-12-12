type Marker[A: Type];
type F[A: Type] where F[A]: Type, F[A]: Marker[A];
