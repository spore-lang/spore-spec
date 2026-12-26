type Decision {
    cases { Yes; No; }
    match (Decision).Yes {};
}
fn decide(d: Decision) -> Int { if d { 1 } else { 0 } }
static result = decide(Decision.Yes {}) - decide(Decision.No {});
