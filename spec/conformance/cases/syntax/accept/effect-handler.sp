fn run() {
    handle fetch() {
        Api.read(let path) => k => k(path),
        0 => 1,
        Api.stop() => _ => 2,
        let x => x,
    }
}
