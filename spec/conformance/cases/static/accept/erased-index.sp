type Tagged[b: Bool] { field value: Bool; }
fn payload[erased b: Bool](x: Tagged[b]) -> Bool { x.value }
fn forward[erased b: Bool](x: Tagged[b]) -> Bool { payload[b](x) }
