import os;
fn unstable(fs: os.FileRead) -> Type {
    Int when (os.Result[os.Path].Ok { ... } = os.current_dir(fs))
}
