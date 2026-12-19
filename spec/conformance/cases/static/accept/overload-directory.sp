import os;

fn from_path(fs: os.FileRead, path: os.Path) ~> os.Result[os.Directory] {
    os.open_dir(fs, path)
}
fn current(fs: os.FileRead) ~> os.Result[os.Directory] {
    os.open_dir(fs, ".")
}
fn configured(fs: os.FileRead, result: os.Result[Str]) ~> os.Result[os.Directory] {
    result.and_then(text => os.open_dir(fs, text))
}
