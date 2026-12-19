# The application can be a record of callbacks. Constructing the exports
# must not invoke a callback, even when it captures runtime state.
type App {
    pub field respond: Int ~> Int;
}

type Exports {
    pub field run: () ~> Int;
}

fn connect(app: App) -> Exports {
    Exports { run: () => app.respond(3) }
}

fn deferred() ~> Int {
    let count = Ref.new(0);
    let exports = connect(App {
        respond: n => {
            Ref.set(count, Ref.get(count) + 1);
            n + Ref.get(count)
        },
    });
    let before = Ref.get(count);
    let first = exports.run();
    let second = exports.run();
    before * 100 + first * 10 + second
}
