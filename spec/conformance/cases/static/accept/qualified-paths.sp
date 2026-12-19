import builtin;
import os;

static file: os.Path = os.Path.from_text("src");
static edge: Path[os.Path, file, file] = Path.refl(file);
static same: builtin.Path[os.Path, file, file] = edge;
static fixed: (file ~~ file) = same;
