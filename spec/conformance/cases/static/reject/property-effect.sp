import os;
type Probe {
    pub property cwd: os.Result[os.Path] = os.current_dir();
}
