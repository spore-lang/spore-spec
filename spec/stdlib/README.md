# 标准库规约

## 包、库与模块

每个 `.sp` 文件定义同名模块。标准库当前提供三个模块：`builtin`、`cubical` 和 `os`。`builtin` 的公开声明预加载到模块外层作用域，裸名可以被本地绑定遮蔽；`import builtin;` 绑定模块名，便于按 `builtin.List` 等限定名访问原声明。`cubical` 与 `os` 均不预加载，须显式导入。导入、再导出及字面量固定引用的规则见 [S-container-scope](../semantics.md#s-container-scope)。

标准库以英语（`en`）为原文语言。每个模块及其公开声明都在源码中提供英文[文档注释](../syntax.md#文档注释)，包括分支、字段、方法和再导出项。第一句说明调用者能构造、取得或观察什么。有前提、计算规则、作用或可见错误时，紧接着写出。跨声明的用法和共用规则由各模块手册解释。

## 查阅目录

[docs.toml](docs.toml) 记录原文语言和分组。每个分组用稳定的键标识，`title` 是显示标题，`members` 按展示顺序列出完整公开名。成员默认沿用其容器的分组，可单独指定。未分组的入口仍出现在模块下。改名或收回公开性时同步更新目录，未知名称和重复归组都会使检查失败。

一句话说明用 `##` 或 `@doc("…")`。分段和示例适合写在 `@doc` 的[块字符串](../syntax.md#块字符串)中。文件模块可以用 `@doc.module`。分组调整只需改目录。其他语言的说明和标题由[外置译文](translations.md)维护。

## 示例与反例

把适合在查阅单个声明时阅读的示例放在该声明的说明里。用 Markdown 排版，行内代码标出参数和关联接口。完整程序用 `spore` 围栏，排版片段用 `text`。带预期结果的示例用[声明属性](../syntax.md#声明属性)引用[符合性案例](../conformance/README.md)，复用案例的源程序和预期。

例如 [`Id.inductor`](builtin.sp) 同时说明了计算和动机的限制。

- `@doc.example("builtin-mltt-computation#from_id")` 选取[反身归纳](../conformance/cases/dynamic/ok/builtin-mltt-computation.sp)中的 `from_id`。名称必须同时出现在程序的顶层和对应的预期绑定里。
- `@doc.example("id-fixed-endpoint-motive")` 展示[固定终点的反例](../conformance/cases/static/reject/id-fixed-endpoint-motive.sp)。该案例预期在静态检查时遭拒，读者能看到哪些参数需要一起变化。

可以引用 `static/accept`、`static/reject`、`dynamic/ok`。有预期绑定时使用 `案例 ID#绑定名`，其余使用案例 ID。示例中展示的类型、值和拒绝条件来自规约。只有匹配当前源码、文法、检查层和绑定的[实现观察](../conformance/protocol.md)通过判定后，才能标明对应实现和版本。

## MLTT 基础与同一类型

`builtin` 提供第一阶段的 MLTT 基础类型、依赖消去器以及基于 `Id` 的相等接口（含过渡期公设 `funext`）。[模块接口](builtin.md#mltt-基础)按类型列出构造与计算，[builtin.sp](builtin.sp) 给出声明和定义体。

## 立方路径与独立立方 Id

`import cubical;` 后可用第二阶段的 Cartesian-Minimal 立方路径 `cubical.Path`（`a ~~ b`）、Kan 原语契约，以及与 `builtin` 保持接口一致的独立立方 `Id` 与 `funext` 定理。该模块标注为未来进入第二阶段后迁回 `builtin`，接口与迁移说明见 [cubical 模块](cubical.md)，定义见 [cubical.sp](cubical.sp)。

## Unix 路径与目录访问

`import os;` 后可用 `os.Path` 表示文件系统的字节路径。纯路径操作、`Result` 和只读目录访问的宿主契约见 [os 模块](os.md)，定义见 [os.sp](os.sp)。
