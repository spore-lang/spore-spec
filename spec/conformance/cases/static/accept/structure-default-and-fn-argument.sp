type Operations { field name: Str = "default"; field keep: Int -> Int; } type Item: Operations { pub fn keep(x: Int) -> Int { x } static extra: Int = 1; } static operations: Operations = Item;
