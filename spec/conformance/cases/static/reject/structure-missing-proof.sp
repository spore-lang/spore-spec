type Proven { field value: Int; field zero: (value ~= 0); } type Item: Proven { static value: Int = 1; }
