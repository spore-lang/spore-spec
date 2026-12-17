import os;
static bytes = match (os.Path.from_text("中").bytes) {
    List[os.Byte].Item {
        value: 228,
        rest: List[os.Byte].Item {
            value: 184,
            rest: List[os.Byte].Item { value: 173, rest: List[os.Byte].Empty {} }
        }
    } => true,
    _ => false
};
