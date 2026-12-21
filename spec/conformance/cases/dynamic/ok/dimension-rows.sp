fn rows(
    T: @r -> Type@<0>,
    left: @r -> T@r, right: @r -> T@r,
    first: left@0 ~~ right@0,
    table: @(r, i) -> T@r @[
        r = 0 => first@i,
        i = 0 => left@r,
        i = 1 => right@r
    ]
) -> (@r -> (left@r ~~ right@r)) {
    @r => table@r
}

static family = @r => Int;
static side = @r => 7 + 1;
static table = @(r, i) => side@r;
static last: Int = rows(family, side, side, Path.refl(8), table)@1@0;
static corner: (table@0@1 ~= 8) = refl(8);
