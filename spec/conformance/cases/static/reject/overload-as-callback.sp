import os;
fn invalid(result: os.Result[Str]) -[os.FileRead]-> os.Result[os.Directory] {
    result.and_then(os.open_dir)
}
