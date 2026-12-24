fn tick(r: Ref[Int]) ~> Int {
    Ref.set(r, Ref.get(r) + 1);
    Ref.get(r)
}

fn observe() ~> (: Int, : Int, : Int, : Int, : Int, : Int) {
    let r = Ref.new(0);
    let xs = Array.from_list[Int]([tick(r), tick(r)]);
    let get = xs.get_or;
    (xs.length, get(0, tick(r)), get(1, 0), get(-1, 7), get(18446744073709551616, 8), Ref.get(r))
}

fn shift(n: Int) -> (Int -> Int) { x => x + n }
static functions = Array.from_list[Int -> Int]([shift(11), shift(20)]);
static captured = functions.get_or(1, shift(0))(22);
static empty = Array.from_list[Int]([]).get_or(0, 9);

static xs = Array.from_list[Int]([4, 8, 4]);
static ordered = (xs.length, xs.get_or(0, 0), xs.get_or(1, 0), xs.get_or(2, 0), xs.get_or(3, 5));
