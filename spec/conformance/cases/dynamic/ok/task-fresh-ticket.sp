import task;
fn Reply(q: Int) -> Type { Int }
fn read() -> task.Task[Int, Reply, Int] { task.Task.request[Int, Reply](1) }

fn twice() ~> (: Int, : Int) {
    let pending = Ref.new[task.Poll[Int, Reply]](task.Poll[Int, Reply].Pending {});
    let send = (t: task.Ticket[Int, Reply]) => {
        let previous = Ref.get(pending);
        let next = match previous {
            task.Poll[Int, Reply].Pending {} => task.Poll[Int, Reply].Ready {
                completed: task.Completed[Int, Reply] { ticket: t, reply: 10 },
            },
            task.Poll[Int, Reply].Ready { completed: let old } => task.Poll[Int, Reply].Ready {
                completed: task.Completed[Int, Reply] {
                    ticket: t, reply: if old.ticket.same(t) { 0 } else { 20 },
                },
            },
        };
        Ref.set(pending, next)
    };
    let d = task.Driver[Int, Reply] {
        submit: send, submit_cleanup: send,
        poll: () => task.Poll[Int, Reply].Pending {},
        wait_any: () => Ref.get(pending),
        cancel: t => task.CancelOutcome[Int, Reply, t.request].Cancelled {},
    };
    task.run(d, task { let a = await read(); (a, await read()) })
}

fn fresh_reads() ~> Int {
    let reads = twice();
    reads.0 * 100 + reads.1
}
