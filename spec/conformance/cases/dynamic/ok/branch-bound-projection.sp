type Label { pub field n: Int; }
type Wrapped { pub field label: Label; as super = label; }

type Package {
    cases {
        Item[T <: Label] { pub field value: T; }
    }
}

fn pack[T <: Label](x: T) -> Package { Package.Item[T] { value: x } }
fn read(p: Package) -> Int {
    match p { Package.Item { value: let x } => x.n }
}

static result = read(pack(Wrapped { label: Label { n: 42 } }));
