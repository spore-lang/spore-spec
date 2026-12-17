import task;

fn sample() -> Int {
    let task = 1;
    let _ = task + 2;
    task {
        let x = await first();
        let y = (await second(x)).value;
        if await ready() {
            await third(x + y)
        } else {
            await a + await b
        }
    }
}
