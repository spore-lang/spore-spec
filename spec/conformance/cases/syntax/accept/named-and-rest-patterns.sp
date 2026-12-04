fn read[A](p: Packet[A]) -> Str { match p { Packet[A].Data.Single { source: let name, payload: _, ... } => name, Packet[A].Closed { source: let source } => source } }
