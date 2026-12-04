fn proof() -> (1 ~= 1) {
    axiom static local: (1 ~= 1);
    local
}
static wrong = local;
