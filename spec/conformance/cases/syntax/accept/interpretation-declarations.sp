type Choice {
    cases { case Left { as Type = Int; } }
    as (Int -> Int) = x => x;
    as Int = 0;
}
static as = 1;
