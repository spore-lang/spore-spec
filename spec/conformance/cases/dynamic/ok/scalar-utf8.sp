static codes: Str.scalars("A\0中🪴") ~= [65, 0, 20013, 129716] = refl([65, 0, 20013, 129716]);

static middle = List.inductor[Int](_ => Int, 0, (x, _, _) => x, Str.scalars("中"));
static verbatim = List.inductor[Byte](_ => Int, 0,
    (b, _, rest) => b.value + 1000 * rest, [0, 255, 65]);
