type Witness {
    pub field value: Int;
    pub field valid: Int;
}
static a: Witness = Witness { value: 47, valid: 12 };
static b: Witness = Witness { value: 47, valid: 99 };
static first: Int = a.valid;
static second: Int = match b { Witness { value: _, valid: let n } => n };
