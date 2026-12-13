# 标准库译文

每个公开入口在 `.sp` 中有一份[英文原文](README.md#查阅目录)。译者只维护帮助读者理解它的文字。[目录](docs.toml)登记原文语言和接受的译本。删除整个 `locales/` 后仍可生成原文。查阅命令见[标准库查询](../../README.md#查阅标准库)。

## 从声明找到译文

以 `builtin.symm` 为例。解析器把 `##` 或 `@doc(...)` 附着到函数声明。工具根据当前包、声明种类和容器路径得到 `(stdlib, fn, builtin.symm)`。简体中文译文是 [locales/zh-Hans/builtin.toml](locales/zh-Hans/builtin.toml) 中 `kind = "fn"`、`name = "builtin.symm"` 的唯一记录。参数、行号、签名排版和读者使用的短名都不参与定位。

- `pub` 成员需要所有外层容器都对外公开。受限公开成员的说明随源码检查，公开手册、搜索和译文集合只收录对外可见的入口。
- 同一作用域内，公开签名与同种类、同名且声明头词法单元一致的单个实现共用一个入口。两处重复写正文会报错。文档工具无法确认的组合会报告冲突。兼容性最终由 [S-static-unique](../semantics.md#s-static-unique) 检查。
- 实例成员和容器侧声明可以同名。遇到两者同名时用 `field:m.T.n` 和 `fn:m.T.n` 分别查阅。改名后的旧译文只出现在维护报告里，新入口需显式复核。
- `builtin.refl` 是 `import` 入口，单独维护说明、弃用信息和示例。当前签名取自最终定义 `builtin.Id.refl`。目标不可见、缺失或循环引用时须先修复原文索引。

## 维护译本

从工作区提取材料，再用同一次提取的 `based_on` 填写译文。需要跨版本复核时保留上一份材料。

```bash
uv run --frozen spore-spec docs -f review -o before.json
uv run --frozen spore-spec docs -f review --baseline before.json -o changes.json
uv run --frozen spore-spec docs -f report -l zh-Hans
uv run --frozen spore-spec docs -f report -l zh-Hans --strict
```

`review` 的 `items` 以 `kind:name` 索引。`source` 列出原文、容器和声明头、再导出目标与示例契约。`signature` 和 `location` 方便回到源码。`template` 是可翻译的正文，`slots` 列出代码。指定前一份提取结果后，`changes` 给出变化字段的前后内容，`removed` 列出已移除的键。命令只读资源，不自动刷新任何翻译依据。

每个译本放在 `locales/<语言标签>/`。每个模块一个 UTF-8 TOML 文件，文件头为 `format = 1`、`language` 和 `module`。文件名、模块名和目录标签必须匹配。每个文件至多 1 MiB。文件和语言目录均不得使用符号链接。模块本身使用 `kind = "module"` 和完整模块名。分组在 [groups.toml](locales/zh-Hans/groups.toml) 中用 `kind = "group"`、分组 ID 和 `title` 维护。

一条 `[[entry]]` 包含 `kind`、`name`、`based_on` 和 `text`。原文有弃用说明时必须附上 `deprecated`。分组用 `title` 代替正文。允许改写叙述和语序，需保留以下内容。

- 行内代码和链接目标的内容及次数保持一致。`~=`、`~~` 与参数名都按原样保留。
- 把 `{{code.1}}` 等代码槽位按原顺序各写一次，独立成行。围栏和程序由原文回填。案例、选中的绑定、结果和实现观察由[符合性套件](../conformance/README.md)提供。
- 不能添加签名、来源、验证状态、自定义字段、原始 HTML、图片或终端控制字符。构建只读取包内登记的资源。

## 复核什么

`based_on` 是 `v1:sha256:` 加上 `source` 的 SHA-256。序列化使用 UTF-8 JSON，按键排序，保留非 ASCII 字符，不加多余空白。摘要涵盖身份、原文语言、正文、弃用说明、声明与容器的公开接口、最终目标，以及按顺序引用的完整程序和所选预期。字段默认值和缺少类型注解的公开静态值保留初始化表达式。提取器不做类型推断。

等价的 `##` 和块字符串、整体缩进、位置、`@since`、分组排序、实现观察不改变正文依据。改变分组标题单独复核。纯实现改动仍需人工判断行为是否改变。改变行为时同步调整原文和案例。尤其要区分同一证明的定义归约和立方路径的显式见证。摘要不能判断译文是否忠实，也无法识别完全相同的接口和文字背后的语义更替。

| 状态 | 处理 |
| --- | --- |
| `current` | 可以发布，计入该语言覆盖 |
| `missing` | 缺译，继续选择下一候选 |
| `outdated` | 依据变化，对照差异复核后再更新摘要 |
| `orphaned` | 已移除、改名或不再对外公开，清理旧记录，不计入覆盖分母 |
| `invalid` | 身份冲突、资源格式错误、字段不完整或保护内容损坏，隔离并诊断 |

`spore-spec check` 检查原文完整性与登记资源的结构错误。缺译或过期待复核时仍可提交原文。`report` 分开统计模块、声明、分组、父语言命中和界面支持。`--strict` 要求所选译本完整且无遗留记录，失败时报告仍可保存，普通发布输出不会写入。未选语言时严格检查所有登记译本。

## 读者得到什么

按 `-l` 的顺序逐一尝试精确标签和文字系统相容的父标签，最后使用原文。标签用 BCP 47，文字系统由锁定的 `langcodes` 数据补全。`zh-TW` 依次尝试 `zh-TW`、`zh-Hant-TW`、`zh-Hant`。没有繁体译文时，`-l zh-TW` 回退到英文原文，`-l zh-TW -l zh-Hans` 会先尝试简体译文。`zh` 和 `zh-CN` 都可匹配简体，显式 `zh-Hant-CN` 保留繁体。`en-GB` 命中 `en` 不计作英国英语的独立翻译。

每条正文和弃用说明整体选择，分组标题单独选择。签名、示例与观察来自同一原文快照。界面文字由工具提供，可单独用 `--ui` 指定。离线手册按当前语言的可用文字搜索，切换语言保留所在声明。没有显式偏好时使用原文，不读取构建机器的语言设置。
