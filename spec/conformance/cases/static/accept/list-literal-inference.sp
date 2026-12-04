static words = ["run", "repo"];
static empty: List[Str] = [];
static one = [1];
static nested = [[], ["run"]];
static reversed = [["run"], []];
static Names = List[Str];
static aliases: Names = [];
fn keep(values: List[Str]) -> List[Str] { values }
static argument = keep([]);
fn no_arguments() -> List[Str] { [] }
static returned = no_arguments();
type Args { field program: Str; field values: List[Str]; }
static args = Args { program: "bootstrap", values: [] };
