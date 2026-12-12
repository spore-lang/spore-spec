import os;
type Probe { as (() -> os.Result[os.Path]) = () => os.current_dir(); }
