type Base { pub field n: Int = 1; }
type Open <: Base { pub field n: Int = 2; }
type Fixed <: Open { pub property n: Int = 3; }
static omitted: (Open {}.n ~= 2) = refl(2);
static supplied: (Open { n: 4 }.n ~= 4) = refl(4);
static fixed: (Fixed {}.n ~= 3) = refl(3);
