import os;
fn make(fs: os.FileRead) ~> (() -> Int) {
    let _ = os.current_dir(fs);
    () => 1
}
type Probe {
    pub field fs: os.FileRead;
    as fn: (() -> Int) = make(fs);
}
