import os;
type Probe { as fn: (() -> os.Result[os.Path]) = () => os.current_dir(); }
