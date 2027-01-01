fn third(p: (: Bool, : Bool, : Int)) -> Int { match p { (_, _, let x) => x } }

fn proof(p: (: Bool, : Bool, : Int)) -> (third(p) ~= third(p)) {
    match p { (let a, let b, let x) when (a, b) => refl(x), _ => refl(third(p)) }
}
