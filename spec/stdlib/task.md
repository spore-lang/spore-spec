# task 模块

[task.sp](task.sp) 定义良基纯异步任务 `Task`、不可中断清理序列 `Cleanup`、长期交互状态机 `Machine`，以及平台异步事件循环能力记录 `Driver`。调用方通过 `import task;` 使用模块。

## 结构化任务与不可中断清理

`Task[Req, Reply, A]` 以请求类型 `Req`、依赖应答族 `Reply: Req -> Type` 与最终结果类型 `A` 构成良基归纳树（位于 `Type@<u \/ v \/ (w + 1)>`）。构造、映射与组合任务全是纯函数 `->`，可以参与静态分析、确定性测试与证明，不引入语言内建的代数作用或续延原语。

- `Done` / `Task.done`：立即产生纯值。
- `Suspend` / `Task.request`：挂起于单个请求并按依赖类型 `Reply(req)` 接收应答。
- `Bracket` / `Task.with_resource`：将原子获取请求 `acquire`、使用体 `use`、不可中断清理 `release: Reply(acquire) -> Cleanup[Req, Reply]` 与后续续接 `next` 打包为同一结构节点。一旦获取完成，退出该作用域前必须执行一次 `release`。正常路径随后执行 `next`，取消路径跳过 `next`。
- `Race` / `Task.race`：先推进左侧。它立即完成时不启动右侧，否则再推进右侧，两路均等待时可以并发。取消败者并等到取消确认及必要清理全部结束，才执行 `next`。
- `All` / `Task.all`：并发提交列表中的全部子任务，按原输入顺序收集结果；外层取消时取消全部活跃子任务并逆序执行已登记清理。
- `Task.sequence`：严格按从左到右顺序依次执行任务列表。
- `Task.bind` 与 `Task.map`：按结构递归续接结果，且只延展 `Bracket`/`Race`/`All` 的 `next` 字段，严格守住资源释放与败者取消的作用域边界。两者当前要求输入结果类型与输出结果类型处于同一宇宙层。

`Cleanup[Req, Reply]` 仅含 `Done` 与 `Step`，与 `Task` 分离。执行器必须通过 `Driver.submit_cleanup` 应答其中的每一步，不得取消清理请求，从而在数据结构层区分普通请求与清理义务。[任务语法与展开](../semantics.md#s-task)、[任务执行契约](../semantics.md#d-task)与[纯组合子案例](../conformance/cases/dynamic/ok/task-pure-combinators.sp)

## 状态机与平台异步驱动

长期运行或无界交互程序不放入良基 `Task`，而是用 `Machine[S, Event, Command]` 表示：`initial` 给出初态，`update: (S, Event) -> (: S, : List[Command])` 是纯全状态转移函数。

- `Machine.step` 执行单步转移。
- `Machine.simulate` 在纯 `->` 世界里对有限事件序列做确定性仿真。
- `run_machine` 在 `~>` 运行时边界无限拉取外部事件，并用 `run` 与 `Task.all` 执行每次转移发出的命令列表。[状态机语义](../semantics.md#d-machine)

`Driver[Req, Reply]` 是普通的运行时能力记录，可以由平台公开模块封装私有操作构造，也可以在测试中自行构造，包含 `submit`、`submit_cleanup`、`poll`、`wait_any` 与 `cancel`。`Completed` 中的 `reply: Reply(ticket.request)` 约束的是应答所携带的请求。驱动还须保持凭证与原始请求的对应关系。例如 `Reply(true) = Int`、`Reply(false) = Bool` 时，编号相同但请求为 `false` 的应答不能交给等待 `true` 的分支。如何保证[凭证身份](../open-questions.md#异步任务抽象与资源清理)仍待决定。`CancelOutcome` 区分 `Cancelled` 与 `AlreadyCompleted`，后者携带已完成获取的应答，供执行器清理。`run` 使用[共用执行器](../semantics.md#d-platform)。平台负责实际 I/O 和事件通知，执行器按 [D-task](../semantics.md#d-task) 决定何时恢复续接。等待 `wait_any`、`cancel` 或清理应答时，平台可以取回控制权。应用仍看到相同的调用签名。

例如工具分支已进入释放时收到计时器应答，执行器先保存该应答。若工具随后完成，计时器的已完成结果直接消费，不再向驱动发送取消。若计时器先完成而工具仍在获取，须等驱动给出 `Cancelled` 或 `AlreadyCompleted`，后一种情况还须完成释放。见[竞争轨迹](../conformance/cases/dynamic/ok/task-race-order.sp)。
