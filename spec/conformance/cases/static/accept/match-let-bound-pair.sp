fn first(pair: (: Int, : Int)) -> Int {
    let (let x, _) = pair;
    x
}

fn proof(left: Int, right: Int) -> (first((left, right)) ~= left) {
    let pair = (left, right);
    let saved = pair;
    let (let right, let left) = saved;
    refl(right)
}
