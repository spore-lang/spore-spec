import os;
pub import os.open_dir;

fn from_path(path: os.Path) -[os.FileRead]-> os.Result[os.Directory] {
    os.open_dir(path)
}
fn current() -[os.FileRead]-> os.Result[os.Directory] {
    open_dir(".")
}
fn configured(result: os.Result[Str]) -[os.FileRead]-> os.Result[os.Directory] {
    result.and_then(text => open_dir(text))
}
