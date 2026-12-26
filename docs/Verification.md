# Verification record · 核验记录

[English](../README.md) · [中文](../README.zh-CN.md) · [Import index · 导入索引](FLT-imports.md) · [Check output · 检查输出](checks.txt)

## AWS Spot rebuild · AWS Spot 重新编译

**PASS · 2026-12-26 00:45:50 UTC** · [Tested commit · 受检提交 `064bc794`](https://github.com/CptDaviJones/Hilberts-Tenth-center-manuscripts-mazur-isogeny-odd-integrality/tree/064bc7947dd0fac06a6cc0e8c285fa7c7c78066d) · [Anthropic FLT `6e837e75`](https://github.com/anthropics/fermats-last-theorem/tree/6e837e75355538c7f80bab5b956861e86c4eacc2) · [Input hashes · 输入摘要](inputs.sha256)

The worker checked out the tested commit and built `MazurOdd` with the pinned Anthropic dependency on a fresh volume. After one restart it resumed from the outputs of this run. The OVH host recorded a pass after checking the build, dependency revision, source files, proof dependencies, named steps, axiom reports and replay. All 123 files in the worker's [input manifest](inputs.sha256) match the Git contents of the tested commit. They cover the Lean sources, verification scripts, Lake configuration, lockfile and toolchain specification.

Spot 实例在新磁盘上拉取受检提交，使用锁定的 Anthropic 依赖构建 `MazurOdd`。实例中途重启一次，随后复用本轮已生成的文件继续编译。OVH 在核对构建、依赖版本、源码、证明依赖、指定步骤、公理报告和内核重放后记录了通过结果。实例生成的[输入清单](inputs.sha256)涵盖 Lean 源码、核验脚本、Lake 配置、依赖锁定文件及工具链版本，全部 123 份文件都与受检提交中的 Git 文件内容一致。

## Results · 核验结果

The target is [L-center-manuscripts-mazur-isogeny-odd-integrality](https://www.goldbach.tech/api/v1/tasks/L-center-manuscripts-mazur-isogeny-odd-integrality). The [public theorem](../MazurOdd.lean) preserves the qualified name and literal proposition from the task snapshot. [The verification script](../scripts/verify.py) checks the stored digest of the proposition, from `by` through `E.j.den`, in UTF-8 with LF newlines and no trailing newline. It does not retrieve the live task.

[公开定理](../MazurOdd.lean) 保留了题面快照的完整声明名和命题文本。[脚本](../scripts/verify.py) 对从 `by` 到 `E.j.den` 的命题正文计算摘要，采用 UTF-8 和 LF 换行，末尾不加换行符。该步骤核对本地快照，不访问平台。

| Check · 检查 | Result · 结果 |
| --- | --- |
| Statement SHA-256 · 命题正文 | `60b7f8ea3e93e2a9b984e6d5192aaebd7b435e3394f44e012b30b84b887c2292` |
| Environment · 环境 | Linux x86-64, Lean 4.33.1 · [toolchain](../lean-toolchain) · [lockfile](../lake-manifest.json) |
| `lake build` | Passed, 19,712 Lake jobs · 构建通过，共 19,712 个 Lake 任务 |
| `lake env lean Examples.lean` | Direct assembly and four applications passed · 三步直接组合和四个推论均通过 |
| `#print axioms` | 7 reports, each containing exactly `propext`, `Classical.choice` and `Quot.sound` · 7 项结果均只含这三项 |
| `leanchecker -v MazurOdd` | 117/117 local modules replayed with imports loaded · 全部本地库模块在加载各自依赖后通过重放 |
| [Proof dependency audit · 证明依赖审计](../scripts/ProofClosure.lean) | 307,857 declarations, 14,950 modules, 0 partial or unsafe declarations · 307,857 个声明，来自 14,950 个模块，无 partial 或 unsafe 声明 |
| Named steps reached · 实际用到的指定步骤 | 21/21, including `point_native`, `arithmetic_descent`, `bad_open`, `regular_at_origin` and `two_cusps` |

The declaration count includes definitions, types and proof terms from Lean, Mathlib, FLT and this project. The audit starts at the public theorem and recursively follows constants. It also follows inductive families, constructors and quotient primitives. The named steps are tested for reachability from the theorem itself. Separate corollaries in [Examples.lean](../Examples.lean) are checked as clients.

声明总数包括 Lean、Mathlib、FLT 和本项目中的定义、类型与证明项。审计从原题定理出发，递归追踪常量以及相关归纳类型、构造子和商类型原语。脚本要求指定步骤确实出现在原题定理的依赖中。[示例](../Examples.lean) 里的推论作为外部调用单独检查。

For example, [ExactGap.lean](../MazurOdd/ExactGap.lean) proves `clean_iff_extends`, used in the stronger `uniform_extension` and in the example assembly. The main theorem uses the coefficient criterion.

例如，[ExactGap.lean](../MazurOdd/ExactGap.lean) 中的 `clean_iff_extends` 用于更强的 `uniform_extension` 和示例组合。主定理直接经过系数判据。

## What the Spot build covered · Spot 构建覆盖了什么

| Count · 数量 | Meaning · 含义 |
| --- | --- |
| 71 | Distinct direct FLT imports in the local library · 本地库直接导入的不同 FLT 模块 |
| 10,888 | FLT modules in the transitive import graph · 递归导入的 FLT 模块，包含直接导入 |
| 10,565 | FLT modules contributing declarations to the theorem audit · 原题证明依赖审计中实际提供声明的 FLT 模块 |

The FLT counts use distinct module names. An independent source check on OVH traced the 71 imports to 505 files under `Definitions`, 5,192 under `P2M` and 5,191 under `Theorems`. The paths, Git blob IDs, sizes and SHA-256 digests matched the source manifest from the [TianyiPeng `9e5f05a1`](https://github.com/TianyiPeng/fermats-last-theorem/tree/9e5f05a13048588eeef806e16f4cb2161801bc8a) build. The [previous check output](https://github.com/CptDaviJones/Hilberts-Tenth-center-manuscripts-mazur-isogeny-odd-integrality/blob/064bc7947dd0fac06a6cc0e8c285fa7c7c78066d/docs/checks.txt) is preserved in Git history. The [current output](checks.txt) records the Anthropic and Mathlib revisions read from the worker's checkouts.

FLT 模块按名称去重。OVH 从 71 个直接导入的模块独立追踪源码，得到 `Definitions` 下 505 份、`P2M` 下 5,192 份、`Theorems` 下 5,191 份。文件路径、Git 对象标识、大小和 SHA-256 摘要均与 [TianyiPeng `9e5f05a1`](https://github.com/TianyiPeng/fermats-last-theorem/tree/9e5f05a13048588eeef806e16f4cb2161801bc8a) 构建时的源码清单相符。Git 历史保留了[上次检查输出](https://github.com/CptDaviJones/Hilberts-Tenth-center-manuscripts-mazur-isogeny-odd-integrality/blob/064bc7947dd0fac06a6cc0e8c285fa7c7c78066d/docs/checks.txt)。[本次检查输出](checks.txt)记录了从实例工作目录读取的 Anthropic 和 Mathlib 实际提交。

`--closure` also checks the imported FLT source set. For each file in lexicographic path order, the script hashes its LF-normalized content and appends the lowercase hex digest, two spaces, the path relative to the FLT root and an LF to a SHA-256 computation. The resulting digest is

`--closure` 也复核导入的 FLT 源文件集合。脚本按相对路径排序，每个文件先统一为 LF 换行并计算 SHA-256，再依次将小写十六进制摘要、两个空格、相对路径和一个 LF 写入总摘要。核验值如下。

```text
fc75a62e5d1cda4bae54ece102f64c4de85d2db54fe0b8ef2f7b3055e7cc2dd7
```

## Check the current revision · 复核当前版本

From the repository root on Linux, first check the input hashes using LF line endings. The remaining commands reproduce the build, proof audit and kernel replay. Reduce thread counts on smaller machines. The number of Lake jobs is distinct from the module count.

在 Linux 仓库根目录执行以下命令。第一条按 LF 换行核对输入摘要，其余命令依次复现构建、证明审计和内核重放。内存较小时可调低并发数。Lake 任务数与模块数的统计口径不同。

```sh
sha256sum -c docs/inputs.sha256
export MATHLIB_NO_CACHE_ON_UPDATE=1
LEAN_NUM_THREADS=28 lake build
LEAN_NUM_THREADS=4 python3 -u scripts/verify.py --closure
LEAN_NUM_THREADS=3 lake env leanchecker -v MazurOdd
```

## Scope · 核验范围

Lean's kernel replayed the 117 local modules with their imports loaded. This run did not replay the entire upstream library from an empty environment or run FLT's `FinalCheck`. The intended mathematical meaning still calls for review against the original problem. Submission and acceptance by [goldbach.tech](https://www.goldbach.tech/) are separate steps.

Lean 内核在载入各自依赖后重放了 117 个本地模块。本次没有从空环境重放整个上游库，也没有运行 FLT 的 `FinalCheck`。形式化命题的数学含义仍需人工对照原题核查。向 [goldbach.tech](https://www.goldbach.tech/) 提交和平台验收是后续独立步骤。
