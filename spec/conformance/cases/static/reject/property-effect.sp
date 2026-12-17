import os;
type Probe {
    pub field fs: os.FileRead;
    pub property cwd: os.Result[os.Path] = os.current_dir(fs);
}
