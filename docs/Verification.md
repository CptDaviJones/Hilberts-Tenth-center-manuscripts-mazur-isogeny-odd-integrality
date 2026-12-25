# Verification record · 核验记录

[English](../README.md) · [中文](../README.zh-CN.md) · [Import index · 导入索引](FLT-imports.md) · [Check output · 检查输出](checks.txt)

## Dependency change · 依赖变更

The current [Anthropic revision](https://github.com/anthropics/fermats-last-theorem/tree/6e837e75355538c7f80bab5b956861e86c4eacc2) and the [TianyiPeng revision used for the Spot build](https://github.com/TianyiPeng/fermats-last-theorem/tree/9e5f05a13048588eeef806e16f4cb2161801bc8a) have identical Git trees for Definitions, P2M and Theorems. The upstream `lakefile.lean`, `lake-manifest.json` and `lean-toolchain` files also match byte for byte. Starting at the 71 direct imports, a local comparison matched all 10,888 paths, Git blob IDs, sizes and SHA-256 digests. The build and replay results below and the archived `checks.txt` refer to the earlier run. The Anthropic pin has been checked at the source and configuration level only.

本地核对了两个固定提交的三个源码目录及上游 Lake 配置、依赖锁定文件与工具链。由 71 个导入入口递归得到的 10,888 份源码路径、Git 对象、大小和 SHA-256 摘要全部相同。下表和 `checks.txt` 中的编译及重放记录来自 TianyiPeng 版本。切换至 Anthropic 地址后已完成源码与配置核对，尚未重新构建。

## Previous build · 历史构建记录

The target is [L-center-manuscripts-mazur-isogeny-odd-integrality](https://www.goldbach.tech/api/v1/tasks/L-center-manuscripts-mazur-isogeny-odd-integrality). The [public theorem](../MazurOdd.lean) preserves the qualified name and literal proposition from the task snapshot. [The verification script](../scripts/verify.py) checks the stored digest of the proposition, from `by` through `E.j.den`, in UTF-8 with LF newlines and no trailing newline. It does not retrieve the live task.

[公开定理](../MazurOdd.lean) 保留了题面快照的完整声明名和命题文本。[脚本](../scripts/verify.py) 对从 `by` 到 `E.j.den` 的命题正文计算摘要，采用 UTF-8 和 LF 换行，末尾不加换行符。该步骤核对本地快照，不访问平台。

| Check · 检查 | Result · 结果 |
| --- | --- |
| Statement SHA-256 · 命题正文 | `60b7f8ea3e93e2a9b984e6d5192aaebd7b435e3394f44e012b30b84b887c2292` |
| Environment · 环境 | Linux x86-64, Lean 4.33.1 · [toolchain](../lean-toolchain) · [original lockfile](https://github.com/CptDaviJones/Hilberts-Tenth-center-manuscripts-mazur-isogeny-odd-integrality/blob/f36ab0f08739713392c0133e2f79146206bfabc6/lake-manifest.json) |
| `lake build` | 117 local library modules, including the entry point · 117 个本地库模块，含原题入口 |
| `lake env lean Examples.lean` | Direct assembly and four applications passed · 三步直接组合和四个推论均通过 |
| `#print axioms` | 7 reports, each containing exactly `propext`, `Classical.choice` and `Quot.sound` · 7 项结果均只含这三项 |
| `leanchecker -v MazurOdd` | 117/117 local modules replayed with imports loaded · 全部本地库模块在加载各自依赖后通过重放 |
| [Proof dependency audit · 证明依赖审计](../scripts/ProofClosure.lean) | 307,857 declarations, 14,950 modules, 0 partial or unsafe declarations · 307,857 个声明，来自 14,950 个模块，无 partial 或 unsafe 声明 |
| Named steps reached · 实际用到的指定步骤 | 21/21, including `point_native`, `arithmetic_descent`, `bad_open`, `regular_at_origin` and `two_cusps` |

The declaration count includes definitions, types and proof terms from Lean, Mathlib, FLT and this project. The audit starts at the public theorem and recursively follows constants. It also follows inductive families, constructors and quotient primitives. The named steps are tested for reachability from the theorem itself. Separate corollaries in [Examples.lean](../Examples.lean) are checked as clients.

声明总数包括 Lean、Mathlib、FLT 和本项目中的定义、类型与证明项。审计从原题定理出发，递归追踪常量以及相关归纳类型、构造子和商类型原语。脚本要求指定步骤确实出现在原题定理的依赖中。[示例](../Examples.lean) 里的推论作为外部调用单独检查。

Of the 117 local library modules, 102 contribute declarations to this audit. The build also includes supporting results for other formulations. For instance, [ExactGap.lean](../MazurOdd/ExactGap.lean) proves `clean_iff_extends`, used in the stronger `uniform_extension` and in the example assembly. The main entry point goes through the coefficient criterion instead.

117 个本地库模块中，有 102 个为主定理的依赖审计提供了声明。其余模块随库一同构建，也服务于其他表述。例如 [ExactGap.lean](../MazurOdd/ExactGap.lean) 中的 `clean_iff_extends` 用于更强的 `uniform_extension` 和示例组合。主定理直接经过系数判据。

## What the Spot build covered · Spot 构建覆盖了什么

| Count · 数量 | Meaning · 含义 |
| --- | --- |
| 71 | Distinct direct FLT imports in the local library · 本地库直接导入的不同 FLT 模块 |
| 10,888 | FLT modules in the transitive import graph · 递归导入的 FLT 模块，包含直接导入 |
| 10,565 | FLT modules contributing declarations to the theorem audit · 原题证明依赖审计中实际提供声明的 FLT 模块 |

The earlier AWS Spot logs record `Built` for 10,866 of these 10,888 modules in the initial run and for the remaining 22 in follow-up runs. Counts use distinct module names in `Definitions`, `P2M` and `Theorems`. We matched the source files against the [FLT revision used for the Spot build](https://github.com/TianyiPeng/fermats-last-theorem/tree/9e5f05a13048588eeef806e16f4cb2161801bc8a) and checked for the corresponding `.olean` files in both working copies. In the standalone checkout each imported source also matched its blob ID in the pinned Git tree. For the standalone build, the local library started without compiled outputs and reused the dependency cache. Timing and the number of Lake jobs vary with the cache.

先前 AWS Spot 的构建日志中，首次运行记录了相关模块中的 10,866 个，后续运行记录了其余 22 个，均有 `Built` 记录。统计按 `Definitions`、`P2M` 和 `Theorems` 下的模块名去重。我们核对了两份工作目录中的源码摘要和相应 `.olean` 文件。独立项目中每份导入源码也逐一匹配了锁定提交中对应的 Git 文件对象标识。独立项目重新编译了本地库，复用了外部依赖缓存。Lake 的任务数会受缓存影响，不能直接当作模块数。

`--closure` also checks the imported FLT source set. For each file in lexicographic path order, the script hashes its LF-normalized content and appends the lowercase hex digest, two spaces, the path relative to the FLT root and an LF to a SHA-256 computation. The resulting digest is

`--closure` 也复核导入的 FLT 源文件集合。脚本按相对路径排序，每个文件先统一为 LF 换行并计算 SHA-256，再依次将小写十六进制摘要、两个空格、相对路径和一个 LF 写入总摘要。核验值如下。

```text
fc75a62e5d1cda4bae54ece102f64c4de85d2db54fe0b8ef2f7b3055e7cc2dd7
```

## Check the current revision · 复核当前版本

Run from the root with pinned dependencies. The Python script uses only the standard library. The second command includes the checks from the first and adds the proof traversal and replay. The project is large. Reduce the thread count on machines with less RAM.

在仓库根目录执行，保留锁定依赖。Python 脚本只使用标准库。第二条命令包含第一条的全部检查，并增加证明依赖追踪与内核重放。内存较小时可降低并发。

```sh
python3 scripts/verify.py
LEAN_NUM_THREADS=3 python3 scripts/verify.py --closure --replay
```

The build emits linter suggestions and deprecation warnings. A successful replay checks each local module against its loaded imports with Lean's own kernel. We did not replay the entire upstream library into an empty environment or run FLT's `FinalCheck`. The historical compilation log counts are recorded observations. A cached rerun will typically skip already built files. Matching the formal statement with its intended interpretation still calls for mathematical review. No Goldbach submission or approval is implied.

构建会输出风格建议及弃用警告。重放使用 Lean 自带的内核，在载入相应依赖后逐个检查本地模块。本次没有从空环境重放整个上游库，也没有运行 FLT 的 `FinalCheck`。历史编译数量来自当时的日志，使用缓存复跑时通常会跳过已编译文件。数学含义仍需人工对照原题核查。以上结果不代表 Goldbach 已收到或验收该证明。
