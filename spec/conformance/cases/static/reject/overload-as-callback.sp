import os;
fn invalid(fs: os.FileRead, result: os.Result[Str]) ~> os.Result[os.Directory] {
    result.and_then(os.open_dir)
}
