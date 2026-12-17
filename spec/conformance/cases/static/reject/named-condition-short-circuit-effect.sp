import os;
fn bad(fs: os.FileRead, b: Bool) ~> Int {
    if h: (b, os.Result[os.Path].Ok { ... } = os.current_dir(fs)) { 1 } else { 0 }
}
