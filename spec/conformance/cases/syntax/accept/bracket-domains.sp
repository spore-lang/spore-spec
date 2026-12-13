static by_type = [A] -[IO]-> R;
static by_index = F[1] -> R;
static by_empty = [] ~= xs -> R;
static by_list = [a] ~= xs -[IO]-> R;
