import builtin;
import os.Path;

static file: Path = Path.from_text("src");
static edge: (file ~~ file) = builtin.Path.refl(file);
static same: builtin.Path[Path, file, file] = edge;
