type Record {
    pub field field_value: Int;
    pub field data: Int;
}
static fielding: Record = Record { field_value: 1, data: 2 };
static field_text = fielding.data;
fn fields(value: Int) -> Int { value }
