type Evidence {
    field p[X]: (X ~= X); field q[X]: (X ~= X) = builtin.path.refl; method r[X]() -> (X ~= X) { builtin.path.refl }
}
