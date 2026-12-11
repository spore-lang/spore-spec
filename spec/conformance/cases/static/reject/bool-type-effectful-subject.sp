import os;
fn has_cwd() -> Bool {
    if os.Result[os.Path].Ok { ... } = os.current_dir() { true } else { false }
}
fn bad(h: has_cwd() as _) -> Int { 0 }
