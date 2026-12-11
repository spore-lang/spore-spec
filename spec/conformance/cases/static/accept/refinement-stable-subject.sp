import os;
fn checked(r: os.Result[os.Path], p: holds(os.Result[os.Path].Ok { ... } = r)) -> Int { 1 }
fn inspect() -> Int {
    let r = os.current_dir();
    if h: os.Result[os.Path].Ok { ... } = r { checked(r, h) } else { 0 }
}
