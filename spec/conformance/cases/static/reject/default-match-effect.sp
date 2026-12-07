import os;
type Probe {
    match os.Result[os.Path].Ok { ... } = os.current_dir();
}
