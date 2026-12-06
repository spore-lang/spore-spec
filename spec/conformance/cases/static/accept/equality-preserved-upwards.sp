type Base { pub field value: Int; }
type Rich <: Base { pub field tag: Bool; }

fn base_view(value: Rich) -> Base { value }
fn equal_at_base(a: Rich, b: Rich, proof: a ~= b) -> (base_view(a) ~= base_view(b)) {
    congr_arg(base_view, proof)
}
