import task;

fn Reply(n: Int) -> Type { Int }
static Job = task.Task[Int, Reply, Int];

static Ticket = task.Ticket[Int, Reply];
# The script assigns distinct numbers to operations. Only the original
# tickets can be returned, even if the same request is issued again.
fn find(ts: List[Ticket], n: Int) -> task.Poll[Int, Reply] {
    List.inductor[Ticket](_ => task.Poll[Int, Reply], task.Poll[Int, Reply].Pending {},
        (t, _, rest) => if t.request == n {
            task.Poll[Int, Reply].Ready {
                completed: task.Completed[Int, Reply] { ticket: t, reply: n },
            }
        } else { rest }, ts)
}

fn completed(ready: Ref[List[Int]], issued: Ref[List[Ticket]]) ~> task.Poll[Int, Reply] {
    let n = match Ref.get(ready) {
        List.Empty {} => 0,
        List.Item { value: let x, rest: let tail } => { Ref.set(ready, tail); x },
    };
    find(Ref.get(issued), n)
}

# Digits are submissions (1, 2), release (7), the outcome of a cancel
# (8 for a committed acquisition, 9 for a stop), then the winner's value.
fn observe(left: Job, right: Job, replies: List[Int], acquired: Bool) ~> Int {
    let log = Ref.new(0);
    let ready = Ref.new(replies);
    let issued = Ref.new[List[Ticket]]([]);
    let send = (t: Ticket) => {
        Ref.set(log, Ref.get(log) * 10 + t.request);
        Ref.set(issued, List[Ticket].Item { value: t, rest: Ref.get(issued) })
    };
    let driver = task.Driver[Int, Reply] {
        submit: send,
        submit_cleanup: send,
        poll: () => task.Poll[Int, Reply].Pending {},
        wait_any: () => completed(ready, issued),
        cancel: t => {
            if acquired {
                Ref.set(log, Ref.get(log) * 10 + 8);
                task.CancelOutcome[Int, Reply, t.request].AlreadyCompleted { reply: t.request }
            } else {
                Ref.set(log, Ref.get(log) * 10 + 9);
                task.CancelOutcome[Int, Reply, t.request].Cancelled {}
            }
        },
    };
    let result = task.run(driver, task.Task.race[Int, Reply, Int, Int](left, right));
    let winner = match result {
        Either.Left { value: let x } => x,
        Either.Right { value: let y } => y,
    };
    Ref.get(log) * 10 + winner
}

static one = task.Task.done[Int, Reply, Int](1);
static timer = task.Task.request[Int, Reply](2);
static tool = task.Task.with_resource[Int, Reply, Int](
    1, _ => one, _ => task.Cleanup.request[Int, Reply](7),
);

fn no_submit() ~> Int { observe(one, timer, [], false) }
fn stop_first() ~> Int { observe(timer, one, [], false) }
fn buffered() ~> Int { observe(tool, timer, [1, 2, 7], false) }
fn tool_first() ~> Int { observe(tool, timer, [1, 7], false) }
fn timer_first() ~> Int { observe(tool, timer, [2], false) }
fn already_acquired() ~> Int { observe(tool, timer, [2, 7], true) }
