@doc.module("""
Pure well-founded tasks, uninterruptible resource cleanup, pure state machines, and the host async driver interface.
Write `import task;` to build pure tasks with `Task` or `task { ... }` and drive them at the `~>` boundary.
""")

@doc("""
A well-founded, uninterruptible cleanup sequence over a dependent request-reply protocol.
An executor must answer every step of a `Cleanup` without cancelling it, even while unwinding a cancelled task.
""")
pub type@<u, v> Cleanup[Req: Type@<u>, Reply: Req -> Type@<v>] {
    cases {
        ## Finishes cleanup with no remaining requests.
        case Done;
        ## Submits one uninterruptible cleanup request and continues with its reply.
        case Step {
            ## The cleanup request to submit to the platform driver.
            pub field request: Req;
            ## Continues cleanup after the platform answers `request`.
            pub field next: Reply(request) -> Cleanup[Req, Reply];
        }
    }

    ## Returns an empty cleanup sequence that performs no requests.
    pub fn@<i, j> noop[R: Type@<i>, P: R -> Type@<j>]() -> Cleanup[R, P];

    ## Submits a single uninterruptible cleanup request and discards its reply.
    pub fn@<i, j> request[R: Type@<i>, P: R -> Type@<j>](req: R) -> Cleanup[R, P];

    ## Runs `first` to completion and then runs `second`.
    pub fn@<i, j> then[R: Type@<i>, P: R -> Type@<j>](
        first: Cleanup[R, P],
        second: Cleanup[R, P],
    ) -> Cleanup[R, P];
}

@doc("""
A pure, well-founded description of an asynchronous computation over requests `Req` and dependent replies `Reply`.
Constructing and combining tasks is pure (`->`); executing them against a platform driver requires `~>`.
""")
pub type@<u, v, w> Task[
    Req: Type@<u>,
    Reply: Req -> Type@<v>,
    A: Type@<w>,
] {
    cases {
        ## Completes immediately with a pure value.
        case Done {
            ## The final value produced by the task.
            pub field value: A;
        }
        ## Suspends on a single platform request and resumes with its dependent reply.
        case Suspend {
            ## The request submitted to the platform driver.
            pub field request: Req;
            ## Computes the remainder of the task from the reply to `request`.
            pub field next: Reply(request) -> Task[Req, Reply, A];
        }
        ## Atomically acquires a resource, runs `use`, guarantees uninterruptible `release`, and continues with `next`.
        case Bracket {
            ## The intermediate result type returned by `use` before release.
            pub field Inner: Type@<w>;
            ## The atomic acquisition request whose completion registers `release`.
            pub field acquire: Req;
            ## Uses the acquired reply to produce an intermediate result.
            pub field use: Reply(acquire) -> Task[Req, Reply, Inner];
            ## Uninterruptible cleanup guaranteed to run once `acquire` succeeds.
            pub field release: Reply(acquire) -> Cleanup[Req, Reply];
            ## Continuation executed only after `release` completes.
            pub field next: Inner -> Task[Req, Reply, A];
        }
        ## Advances the left task first. If it suspends, starts the right task. Waits for loser cancellation and cleanup.
        case Race {
            ## The common result type produced by either branch.
            pub field Branch: Type@<w>;
            ## The first competing task branch.
            pub field left: Task[Req, Reply, Branch];
            ## The second competing task branch.
            pub field right: Task[Req, Reply, Branch];
            ## Continuation executed after the loser has finished cleanup.
            pub field next: Branch -> Task[Req, Reply, A];
        }
        ## Runs all child tasks concurrently, collects results in input order, and continues with `next`.
        case All {
            ## The result type of each child task in `items`.
            pub field Item: Type@<w>;
            ## The list of child tasks to run concurrently.
            pub field items: List[Task[Req, Reply, Item]];
            ## Continuation receiving the ordered list of results.
            pub field next: List[Item] -> Task[Req, Reply, A];
        }
    }

    ## Wraps a pure value as an immediately completed task.
    pub fn@<i, j, k> done[R: Type@<i>, P: R -> Type@<j>, X: Type@<k>](
        value: X,
    ) -> Task[R, P, X];

    ## Suspends once and passes the dependent reply to `next`. Its task may return a value at another universe level.
    pub fn@<i, j, k> request_then[R: Type@<i>, P: R -> Type@<j>, X: Type@<k>](
        req: R, next: P(req) -> Task[R, P, X],
    ) -> Task[R, P, X];

    ## Suspends on a single request and returns its reply as the task result.
    pub fn@<i, j> request[R: Type@<i>, P: R -> Type@<j>](
        req: R,
    ) -> Task[R, P, P(req)];

    @doc("""
    Sequences `first` and passes its result to `next`.
    Preserves `Bracket`, `Race`, and `All` scope boundaries so cleanup and loser cancellation finish before `next` starts.
    """)
    pub fn@<i, j, k> bind[R: Type@<i>, P: R -> Type@<j>, X: Type@<k>, Y: Type@<k>](
        first: Task[R, P, X],
        next: X -> Task[R, P, Y],
    ) -> Task[R, P, Y];

    ## Transforms the final value of `source` with a pure function without altering its request structure.
    pub fn@<i, j, k> map[R: Type@<i>, P: R -> Type@<j>, X: Type@<k>, Y: Type@<k>](
        source: Task[R, P, X],
        transform: X -> Y,
    ) -> Task[R, P, Y];

    @doc("""
    Acquires a resource atomically through `acquire`, runs `use`, and guarantees uninterruptible `release`.
    Release runs both on normal completion before any outer continuation and on cancellation.
    """)
    pub fn@<i, j, k> with_resource[R: Type@<i>, P: R -> Type@<j>, X: Type@<k>](
        acquire: R,
        use: P(acquire) -> Task[R, P, X],
        release: P(acquire) -> Cleanup[R, P],
    ) -> Task[R, P, X];

    ## Starts `left` first. An immediate left result skips `right`. Otherwise waits for loser cancellation and cleanup.
    pub fn@<i, j, k> race[R: Type@<i>, P: R -> Type@<j>, X: Type@<k>, Y: Type@<k>](
        left: Task[R, P, X],
        right: Task[R, P, Y],
    ) -> Task[R, P, Either[X, Y]];

    ## Runs every task in `items` concurrently and collects their results in input order.
    pub fn@<i, j, k> all[R: Type@<i>, P: R -> Type@<j>, X: Type@<k>](
        items: List[Task[R, P, X]],
    ) -> Task[R, P, List[X]];

    ## Runs every task in `items` one after another from left to right and collects their results in order.
    pub fn@<i, j, k> sequence[R: Type@<i>, P: R -> Type@<j>, X: Type@<k>](
        items: List[Task[R, P, X]],
    ) -> Task[R, P, List[X]];
}

@doc("""
A pure state machine for long-running or unbounded interactive programs.
Each transition is pure and total; unbounded event loops live in the runtime driver `run_machine`.
""")
pub type@<u, v, w> Machine[S: Type@<u>, Event: Type@<v>, Command: Type@<w>] {
    ## The initial state before any event arrives.
    pub field initial: S;
    ## Pure, total state transition producing the next state and commands to run.
    pub field update: (S, Event) -> (: S, : List[Command]);

    ## Advances `machine` by one event and returns both the next state and emitted commands.
    pub fn@<i, j, k> step[State: Type@<i>, Ev: Type@<j>, Cmd: Type@<k>](
        machine: Machine[State, Ev, Cmd],
        state: State,
        event: Ev,
    ) -> (: State, : List[Cmd]);

    ## Deterministically simulates `machine` over a finite list of events in pure code and returns the final state.
    pub fn@<i, j, k> simulate[State: Type@<i>, Ev: Type@<j>, Cmd: Type@<k>](
        machine: Machine[State, Ev, Cmd],
        events: List[Ev],
    ) -> State;
}

## The executor issues one ticket per submission. Copies share one completion right.
pub type@<u, v> Ticket[Req: Type@<u>, Reply: Req -> Type@<v>] {
    ## The original request bound by the executor before dispatch.
    pub field request: Req;
    field id: Int;
    ## Tests whether two tickets identify the same submission, even after completion.
    pub method same(other: Ticket[Req, Reply]) -> Bool { id == other.id }
}

## Pairs a completed ticket with a reply typed by that ticket's original request.
pub type@<u, v> Completed[Req: Type@<u>, Reply: Req -> Type@<v>] {
    ## The ticket whose operation finished.
    pub field ticket: Ticket[Req, Reply];
    ## The dependent reply corresponding to `ticket.request`.
    pub field reply: Reply(ticket.request);
}

## The result of checking for a completion. Only a non-blocking poll may return `Pending`.
pub type@<u, v> Poll[Req: Type@<u>, Reply: Req -> Type@<v>] {
    cases {
        ## No submitted request has completed yet.
        case Pending;
        ## At least one request completed and yielded a dependent reply.
        case Ready {
            ## The completed ticket and its reply.
            pub field completed: Completed[Req, Reply];
        }
    }
}

## Outcome of cancelling an in-flight ticket, preventing silent resource loss when completion races cancellation.
pub type@<u, v> CancelOutcome[Req: Type@<u>, Reply: Req -> Type@<v>, req: Req] {
    cases {
        ## Cancellation took effect before the host committed a result or resource.
        case Cancelled;
        ## The host had already completed `req` before cancellation arrived.
        case AlreadyCompleted {
            ## The committed reply, which must still be passed to `Cleanup` if it owns a resource.
            pub field reply: Reply(req);
        }
    }
}

@doc("""
A runtime record for a platform event source or a test driver.
Separates ordinary cancellable submissions (`submit`) from uninterruptible cleanup submissions (`submit_cleanup`).
""")
pub type@<u, v> Driver[Req: Type@<u>, Reply: Req -> Type@<v>] {
    ## Retains the issued ticket and submits its cancellable request without blocking.
    pub field submit: Ticket[Req, Reply] ~> Unit;
    ## Retains the issued ticket and submits its uninterruptible cleanup request.
    pub field submit_cleanup: Ticket[Req, Reply] ~> Unit;
    ## Checks once for a completed request without blocking.
    pub field poll: () ~> Poll[Req, Reply];
    ## Waits for a completion and returns `Ready` with its original ticket. Returning `Pending` is a driver error.
    pub field wait_any: () ~> Poll[Req, Reply];
    ## Attempts to cancel an in-flight ticket and reports whether a reply had already committed.
    pub field cancel: (ticket: Ticket[Req, Reply]) ~> CancelOutcome[Req, Reply, ticket.request];
}

@doc("""
Runs a well-founded `Task` through the shared executor. The platform can resume a suspended driver call once.
Honors `Bracket` atomic acquire-release, uninterruptible `Cleanup`, and structured `Race`/`All` cancellation.
Other completions arriving during a release wait until that cleanup finishes.
""")
pub fn@<u, v, w> run[Req: Type@<u>, Reply: Req -> Type@<v>, A: Type@<w>](
    driver: Driver[Req, Reply],
    entry: Task[Req, Reply, A],
) ~> A;

@doc("""
Runs a pure `Machine` indefinitely at the `~>` boundary by pulling events from `next_event` and executing emitted tasks through `driver`.
""")
pub fn@<u, v, w, x> run_machine[
    Req: Type@<u>,
    Reply: Req -> Type@<v>,
    S: Type@<w>,
    Event: Type@<x>,
](
    driver: Driver[Req, Reply],
    next_event: () ~> Event,
    machine: Machine[S, Event, Task[Req, Reply, Unit]],
) ~> Unit;
