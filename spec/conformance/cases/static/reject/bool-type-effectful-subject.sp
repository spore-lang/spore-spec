import os;
fn has_cwd(fs: os.FileRead) ~> Bool {
    if os.Result[os.Path].Ok { ... } = os.current_dir(fs) { true } else { false }
}
fn bad(fs: os.FileRead, h: when (has_cwd(fs))) ~> Int { 0 }
