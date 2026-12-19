import os;

static codes: Str.scalars("A\0中🪴") ~= [65, 0, 20013, 129716] = refl([65, 0, 20013, 129716]);
static encoded: os.Path.from_text("中").bytes ~= [228, 184, 173] = refl([228, 184, 173]);

static middle = List.inductor[Int](_ => Int, 0, (x, _, _) => x, Str.scalars("中"));
static utf8 = List.inductor[os.Byte](_ => Int, 0,
    (b, _, rest) => b.value + 1000 * rest, os.Path.from_text("中").bytes);
static verbatim = List.inductor[os.Byte](_ => Int, 0,
    (b, _, rest) => b.value + 1000 * rest, [0, 255, 65]);
