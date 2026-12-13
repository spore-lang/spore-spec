type Box[A: Type] {
    pub fn first(x: A) -> Int { 0 }
    pub fn second(x: Int) -> Int { 1 }
    pub overload classify { Box[A].first; Box.second; }
}

static text = Box[Str].classify("x");
static number = Box[Str].classify(7);
