# 语法桥接器与声明头检查器

本目录提供 Ohm 文法解析、CST / 结构树投影、词法运算符与重载绑定、声明头静态检查及文档 / 绑定提取。默认加载 `spec/grammar/spore.ohm` 与 `spec/grammar/prelude.sp`。

## CLI 用法

```bash
npm test --prefix syntax
node syntax/cst.mjs <FILE.sp>          # CST 金树 JSON
node syntax/cst.mjs <FILE.sp> --shape  # 分组消解后的结构树
node syntax/cst.mjs --batch            # Python 套件批量调用（stdin JSON）
```

批量模式支持 `recognize`、`cst`、`shape`、`headers`、`bindings` 与 `documentation`（详见 `syntax/cst.mjs`）。

## 模块结构

所有生产模块均从 `cst.mjs` 可达（由 `syntax/knip.json` 门禁强制保证）：

- `cst.mjs` / `block-strings.mjs` / `source-tree.mjs`：解析、块字符串词法与带 UTF-8 字节区间的源码树。
- `overload-bindings.mjs`：词法作用域内的运算符登记与重载引用绑定。
- `documentation.mjs`：公开文档与顶层绑定提取。
- `headers.mjs` / `purity.mjs` / `task.mjs` / `inferability.mjs` / `conditions.mjs` / `receivers.mjs` / `records.mjs` / `interpretations.mjs`：声明头静态检查器（供 `spore-spec check` 与 `spore-spec check-headers` 使用）。

完整规则定义以 [spec/syntax.md](../spec/syntax.md)、[spec/semantics.md](../spec/semantics.md) 与 [proofs/](../proofs/) 为准。
