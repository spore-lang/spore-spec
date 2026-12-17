import os;
fn checked(r: os.Result[os.Path], p: when (os.Result[os.Path].Ok { ... } = r)) -> Int { 1 }
fn inspect(fs: os.FileRead) -> Int {
    let r = os.current_dir(fs);
    if h: os.Result[os.Path].Ok { ... } = r { checked(r, h) } else { 0 }
}
