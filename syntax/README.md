# 语法桥接器与结构预言机

本目录提供 Ohm 文法解析、CST 投影、声明头检查及规范单元测试预言机。默认加载 `spec/grammar/spore.ohm` 与 `spec/grammar/prelude.sp`。

## CLI 用法

```bash
npm test --prefix syntax
node syntax/cst.mjs <FILE.sp>          # CST 金树 JSON
node syntax/cst.mjs <FILE.sp> --shape  # 分组消解后的结构树
node syntax/cst.mjs --batch            # Python 套件批量调用（stdin JSON）
```

批量模式支持 `recognize`、`cst`、`shape`、`headers`、`bindings` 与 `documentation`（详见 `syntax/cst.mjs`）。

## 主要模块

- `cst.mjs` / `block-strings.mjs` / `source-tree.mjs`：解析、块字符串词法与带 UTF-8 字节区间的源码树。
- `headers.mjs` / `inferability.mjs` / `receivers.mjs` / `records.mjs` / `purity.mjs`：声明头检查器（供 `spore-spec check-headers` 使用）。
- `operators.mjs` / `overload-bindings.mjs`：运算符分组与封闭重载选择。
- `conditions.mjs` / `interpretations.mjs` / `integers.mjs` / `integer-division.mjs` / `erasure.mjs` / `task.mjs`：对应规范条款的可执行参考模型与回归测试。

完整规则定义以 [spec/syntax.md](../spec/syntax.md) 与 [spec/semantics.md](../spec/semantics.md) 为准。
