import os;
static Ready = os.Result[os.Path] when (os.Result[os.Path].Ok { ... } = self);
fn wrong() -> Ready {
    if os.Result[os.Path].Ok { ... } = os.current_dir() {
        os.current_dir()
    } else {
        os.Result[os.Path].Ok { value: os.Path.from_text("/") }
    }
}
