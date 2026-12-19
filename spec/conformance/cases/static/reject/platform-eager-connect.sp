static App = () ~> Int;
type Exports { pub field status: Int; }
fn connect(app: App) -> Exports { Exports { status: app() } }
