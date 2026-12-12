import os;
fn has_cwd() -> Bool {
    if os.Result[os.Path].Ok { ... } = os.current_dir() { true } else { false }
}
fn bad(h: when (has_cwd())) -> Int { 0 }
