import builtin;

module fs {
    pub type Path { pub field raw: Str; }
    pub fn from_text(text: Str) -> Path { Path { raw: text } }
}

static file: fs.Path = fs.from_text("src");
static edge: Path[fs.Path, file, file] = Path.refl(file);
static same: builtin.Path[fs.Path, file, file] = edge;
static fixed: (file ~~ file) = same;
