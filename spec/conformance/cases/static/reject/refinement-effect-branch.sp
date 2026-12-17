import os;
static Ready = os.Result[os.Path] when (os.Result[os.Path].Ok { ... } = self);
fn wrong(fs: os.FileRead) ~> Ready {
    if os.Result[os.Path].Ok { ... } = os.current_dir(fs) {
        os.current_dir(fs)
    } else {
        os.Result[os.Path].Ok { value: os.Path.from_text("/") }
    }
}
