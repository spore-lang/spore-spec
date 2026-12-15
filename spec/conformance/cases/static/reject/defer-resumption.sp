effect Stop { fn now() -> Unit; }
fn bad() -> Unit {
    handle Stop.now() { Stop.now() => k => { defer k(()); () } }
}
