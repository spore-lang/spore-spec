# 标准库规约

## 包、库与模块

每个 `.sp` 文件定义同名模块。`builtin` 的公开声明预加载到模块外层作用域，裸名可以被本地绑定遮蔽。`import builtin;` 绑定模块名，便于按 `builtin.List` 等限定名访问原声明。导入、再导出及字面量固定引用的规则见 [S-container-scope](../semantics.md#s-container-scope)。

## MLTT 基础

`builtin` 提供基础类型和依赖消去器。[模块接口](builtin.md#mltt-基础)按类型列出构造与计算，[builtin.sp](builtin.sp) 给出声明和定义体。

### 路径与相等

`a ~= b` 使用 `builtin.Path`。运输、路径归纳及其反身计算的接口见 [builtin 的路径操作](builtin.md#路径与相等)。

## Unix 路径与目录访问

`import os;` 后可用 `os.Path` 表示文件系统的字节路径。纯路径操作、`Result` 和只读目录访问的宿主契约见 [os 模块](os.md)，定义见 [os.sp](os.sp)。
