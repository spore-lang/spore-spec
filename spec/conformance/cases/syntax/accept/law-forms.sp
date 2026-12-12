type Evidence {
    field p: [X] -> (X ~= X); field q: [X] -> (X ~= X) = [X] => builtin.refl(X); method r[X]() -> (X ~= X) { builtin.refl(X) }
}
