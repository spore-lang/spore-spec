import os;

fn outcome(result: os.Result[Int]) -> Str {
    match result {
        os.Result[Int].Ok { value: 8 } => "eight",
        os.Result[Int].Ok { ... } => "other",
        os.Result[Int].Err { error: let e } => e.reason
    }
}
static ok: os.Result[Int] = os.Result[Int].Ok { value: 7 };
static err: os.Result[Int] = os.Result[Int].Err { error: os.Error { reason: "first error" } };
fn next(n: Int) -> os.Result[Int] {
    os.Result[Int].Err { error: os.Error { reason: "next error" } }
}
static mapped: Str = outcome(ok.map(n => n + 1));
static mapped_error: Str = outcome(err.map(n => n + 1));
static chained: Str = outcome(ok.and_then(next));
static chained_error: Str = outcome(err.and_then(next));
