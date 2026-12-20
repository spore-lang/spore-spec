import task;

fn Reply(q: Int) -> Type { Int }
static Ticket = task.Ticket[Int, Reply];

# The losing acquisition and both steps of the winner's cleanup request 7.
# Reply in submission order, never looking up a ticket by its request.
fn cleanup_ticket() ~> (: Int, : Int, : Int) {
    let pending = Ref.new[List[Ticket]]([]);
    let waits = Ref.new(0);
    let releases = Ref.new(0);
    let send = (t: Ticket) => {
        let queue = Ref.get(pending);
        Ref.set(pending, List.inductor[Ticket](
            _ => List[Ticket], [t],
            (u, _, rest) => List[Ticket].Item { value: u, rest: rest }, queue,
        ))
    };
    let driver = task.Driver[Int, Reply] {
        submit: send,
        submit_cleanup: t => {
            Ref.set(releases, 100 * Ref.get(releases) + t.request);
            send(t)
        },
        poll: () => task.Poll[Int, Reply].Pending {},
        wait_any: () => match Ref.get(pending) {
            List.Empty {} => task.Poll[Int, Reply].Pending {},
            List.Item { value: let t, rest: let tail } => {
                Ref.set(pending, tail);
                let i = Ref.get(waits);
                Ref.set(waits, i + 1);
                let reply = match i { 0 => 1, 1 => 17, 2 => 6, _ => 8 };
                task.Poll[Int, Reply].Ready {
                    completed: task.Completed[Int, Reply] { ticket: t, reply: reply },
                }
            },
        },
        cancel: t => {
            Ref.set(releases, -1);
            task.CancelOutcome[Int, Reply, t.request].Cancelled {}
        },
    };
    let left = task.Task.with_resource[Int, Reply, Int](
        1, x => task.Task.done[Int, Reply, Int](x),
        _ => task.Cleanup[Int, Reply].Step {
            request: 7, next: x => task.Cleanup.request[Int, Reply](x + 1),
        },
    );
    let right = task.Task.with_resource[Int, Reply, Int](
        7, x => task.Task.request[Int, Reply](x),
        handle => task.Cleanup.request[Int, Reply](handle),
    );
    let result = task.run(driver, task.Task.race[Int, Reply, Int, Int](left, right));
    let winner = match result { Either.Left { value: let n } => n, _ => 0 };
    # Release 7, then 6 + 1, then the buffered handle 17, with no cancel.
    (winner, Ref.get(releases), Ref.get(waits))
}
