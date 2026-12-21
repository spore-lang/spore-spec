fn@<u, v> same[A: Type@<u>]() -> (
    List.inductor@<u, v>[A] ~= List.induct@<u, v>[A]
) {
    refl(List.induct@<u, v>[A])
}
