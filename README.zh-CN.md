# Mazur 同源问题中 j 不变量在奇素数处的整性

[English](README.md) · [Lean 入口](MazurOdd.lean) · [组合示例](Examples.lean) · [FLT 导入索引](docs/FLT-imports.md) · [核验记录](docs/Verification.md)

本仓库用 Lean 4 证明 [goldbach.tech](https://www.goldbach.tech/) 的原题 [L-center-manuscripts-mazur-isogeny-odd-integrality](https://www.goldbach.tech/api/v1/tasks/L-center-manuscripts-mazur-isogeny-odd-integrality)。证明可以在下方锁定的独立 Lake 环境中检查。**尚未向 [goldbach.tech](https://www.goldbach.tech/) 提交，也未获平台验收。**

## 证明了什么

设 $`E/\mathbb{Q}`$ 为椭圆曲线，$`Q\in E(\overline{\mathbb{Q}})`$ 的阶 $`N`$ 是素数，且 $`N=11`$ 或 $`N\geq17`$。假设每个 $`\sigma\in\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})`$ 都把 $`Q`$ 送到它的某个倍点。换言之，循环子群 $`\langle Q\rangle`$ 在 Galois 作用下稳定，生成元允许取在代数闭包中。

那么对每个奇素数 $`p`$，都有 $`p\nmid\mathrm{den}(j(E))`$。等价地，$`j(E)\in\mathbb{Z}[1/2]`$。**结论覆盖 $`p=N`$**，允许分母含有因子 2。

### 为什么排除 $`N=13`$？

$`N=11`$ 或 $`N\geq17`$ 是 goldbach.tech 原题的条件。原题要求 `(addOrderOf Q).Prime`，并明确写出 `addOrderOf Q = 11 ∨ 17 ≤ addOrderOf Q`。对于素数 $`N`$，这与 Mazur 原论文定理 1 的条件 $`N=11`$ 或 $`N>13`$ 等价。Mazur 的结论是 $`j(E)`$ 为整数，本题要求它在每个奇素数处为整。 [goldbach.tech 原题](https://www.goldbach.tech/api/v1/tasks/L-center-manuscripts-mazur-isogeny-odd-integrality) · [Mazur，《Rational isogenies of prime degree》](https://www.math.columbia.edu/~goldfeld/Mazur-Goldfeld1978.pdf)

当 $`N=13`$ 时，模曲线 $`X_0(13)`$ 的亏格为零，雅可比簇 $`J_0(13)`$ 是平凡的，所以尖点差类 $`C=[0-\infty]`$ 为零。下面的证明需要 $`C\ne0`$，才能从 $`tC=C`$ 和 $`tC=0`$ 得出矛盾。

```lean
import MazurOdd

#check Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality
#print axioms Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality
```

[Examples.lean](Examples.lean) 单独导入库入口，重新组合各步，并给出四个推论。`level_not_dvd_den` 专门取 $`p=N`$，`j_den_power_of_two` 给出分母为 2 的非负整数次幂。`rational_odd` 和 `five_integral` 分别处理有理点和素数 5 的特例。

## 证明路线

反设某个奇素数 $`p`$ 整除 $`j(E)`$ 的分母。证明的关键是找到**同一个** Hecke 算子 $`t`$，使它一方面固定非零尖点类 $`C`$，另一方面由局部积分迫使 $`tC=0`$。以下按数学依赖说明各步。I7、I8、I9 是本项目沿用的步骤编号。

```mermaid
flowchart TD
    A["goldbach.tech 原始命题"]
    A --> B["Galois 稳定循环子群"]
    B --> C["构造实际模点 x"]
    C --> D["反设 j 在奇素数 p 处有极点"]
    D --> E["Eisenstein 商的有理不变元有限"]
    E --> F["选取 t，使 tD 为扭点且 tC = C ≠ 0"]
    F --> G["两种反证方案"]
    G --> H["A. 经典 Mazur 方案"]
    H --> I["约化核无扭"]
    I --> J["尖点处的形式浸入"]
    J --> K["截面刚性迫使 x = ∞"]
    G --> L["B. 局部积分方案（本文采用）"]
    L --> M["Hecke 作用与微分展开"]
    M --> N["尖点整弧与局部积分"]
    N --> O["若 tD 为扭点，则 tC = 0"]
    K --> P["矛盾"]
    P --> Q["j 在所有奇素数处均为整"]
    Q -.-> R["goldbach.tech 提交（待办）"]
    O --> P
    click A href "https://www.goldbach.tech/"
    click R href "https://www.goldbach.tech/"
    classDef selected fill:#ddf4e4,stroke:#27824b,color:#143e25
    class L,M,N,O selected
```

图中 $`D=[x-\infty]`$，$`C=[0-\infty]`$。两条路线共用 Eisenstein 商给出的扭性结论，分歧在于如何从这里推出矛盾。

**为什么选择局部积分方案？** 经典 Mazur 方案需要在同一整模型上构造相应的映射，证明它在尖点处是形式浸入，再用截面刚性推出 $`x=\infty`$。选择路线时，我们还缺少把这些步骤接起来的 Lean 引理。尤其在 $`p=N`$ 的坏约化情形，还要把 $`tD`$ 放进具有合适坐标的约化核，并证明该核无扭。

局部积分方案可以直接利用 $`tD`$ 的扭性。I8 在包括 $`p=N`$ 的情形下构造整弧，I9 通过积分消失和 Hecke 作用推出 $`tC=0`$，与 $`tC=C\ne0`$ 矛盾。因此本证明无需另行完成经典方案中的形式浸入和截面刚性论证。

### 1. I7 从实际同源得到尖点参数

[ActualPole.lean](MazurOdd/ActualPole.lean) 将 Vélu 商曲线与模多项式联系起来。[DiskPoint.lean](MazurOdd/DiskPoint.lean) 的 `actual_parameter` 和 [DiskBridge.lean](MazurOdd/DiskBridge.lean) 的 `point_native` 给出 $`X_0(N)`$ 上的有理点 $`x`$，以及 $`0\ne q\in p\mathbb{Z}_p`$。按极点阶选择方向后，$`j(q),j(q^N)`$ 正好是 $`E`$ 和 $`E/\langle Q\rangle`$ 的两个 $`j`$ 值。

在 $`J_0(N)`$ 上记 $`D=[x-\infty]`$，$`C=[0-\infty]`$。有理性保证 $`D`$ 受到 Galois 作用时保持不变。

### 2. 算术下降选出 Hecke 算子

[FLTEntry.lean](MazurOdd/FLTEntry.lean) 的 `arithmetic_descent` 调用 FLT 的 Eisenstein 商有理不变元有限性定理。由此得到 $`D`$ 在商中的像有有限阶。[FiniteDescent.lean](MazurOdd/FiniteDescent.lean) 的 `fixes_cusp_descent` 将结论提升回雅可比簇，得到 Eisenstein 取值为 1 的 $`t`$，满足

$$
tC=C\ne0,\qquad \exists m\in\mathbb{Z}_{>0},\quad m(tD)=0.
$$

这一步只需 $`tD`$ 有有限阶，$`D`$ 的阶无需另作假设。商的有限性已经提供了这里所需的算术输入，主证明无需另建单层 Kummer 估计。

### 3. I8 在无穷远尖点构造整延拓

[CurvePin.lean](MazurOdd/CurvePin.lean) 的 `pinned` 保证同一个 Abel–Jacobi 泛点 $`y`$ 在每个位置 $`w`$ 特化为 $`[w-\infty]`$。接下来要让它在无穷远尖点的整形式圆盘上有定义。

- [GraphPair](MazurOdd/GraphPair.lean) 与 [GraphFibre](MazurOdd/GraphFibre.lean) 构造移动截面与固定截面的图之差所对应的线丛。两截面重合时，纤维上的线丛平凡。
- **坏约化 $`p=N`$ 的处理在 [BadOpen.lean](MazurOdd/BadOpen.lean) 中。** `bad_open` 对光滑纤维和退化为两条直线的纤维分层，利用 `I.hbadV5` 证明纤维上线丛代数等价于零的条件是开条件。这样 [`near_graph`](MazurOdd/BaseGraph.lean) 和 [`near_aj`](MazurOdd/NearAJ.lean) 可在尖点附近使用相对 Picard 簇的单位分支。
- [`integral_exists`](MazurOdd/IntegralAJ.lean) 与 [`uniform_stalk`](MazurOdd/StalkAJ.lean) 把构造带到尖点处的局部环。[`denom_unit`](MazurOdd/AtCuspPrime.lean) 和 [`stalk_regular`](MazurOdd/IntegralConclusion.lean) 证明有限组坐标都能写成分式，且分母在圆盘展开中的常数项为单位。这正是 [`RegularAtOrigin`](MazurOdd/LocalRegular.lean)。
- `clean_of_regular` 排除所有正次系数分母中的 $`p`$ 因子。利用[坐标判据](MazurOdd/FinalCriterion.lean)可将 $`y`$ 延拓到 $`\mathbb{Z}_p[[q]]`$。[`arc_of_extension`](MazurOdd/DiskExtension.lean) 随后给出从零点到 $`D`$ 的整弧，端点在相应的标量扩张下比较。

[`bad_reduction_extension`](MazurOdd/MazurIsogenyOddIntegrality.lean) 把 $`p=N`$ 单列成可直接调用的定理。`uniform_extension` 还说明可先固定模型，再对所有素数选择坐标。

### 4. I9 用局部积分和第二个尖点推出矛盾

[ActualHecke.lean](MazurOdd/ActualHecke.lean) 的 `Pin.traces` 与 `Pin.zero` 给出 Hecke 作用的相容性及在尖点 0 的特化。对整弧施加 $`t`$ 后，端点 $`tD`$ 是扭点。[`point_torsion`](MazurOdd/PointZero.lean) 先乘以扭点的阶得到闭弧，再在特征零的域中消去这个倍数，故相应积分为零。这里允许扭点的阶被 $`p`$ 整除。

若对数导数有非零的正次系数，[`exists_primeWord_tsum_ne_zero`](MazurOdd/CuspPrime.lean) 会找出一串素数 Hecke 算子，使相应积分非零。这是使用 $`p>2`$ 的关键位置。[RigidArc.lean](MazurOdd/RigidArc.lean) 的 `word_integral`、`rigid_arc` 和 `rigid_generic` 因而迫使 $`ty=0`$。在另一个尖点 0 特化，[TwoCusps.lean](MazurOdd/TwoCusps.lean) 的 `fixes_specialization` 给出 $`tC=0`$，与第 2 步矛盾。`two_cusps` 完成反证。

### 5. 如何在代码里追踪主证明

[原题入口](MazurOdd.lean) 调用 [`mazur_isogeny_odd_integrality`](MazurOdd/MazurIsogenyOddIntegrality.lean)。其[内部证明](MazurOdd/IntegralConclusion.lean) 由 `regular_at_origin` 提供所需证据，再经过下列判据。

```text
from_local_regular → from_denominators → from_coefficients
→ from_model_extension → from_extension → no_pole_of_extension → two_cusps
```

如想先读最短的组合过程，建议看 [Examples.lean 的两个定理](Examples.lean#L16-L32)。`via_actual_kernel` 从原题假设构造参数，`exclude_parameter` 用 `uniform_extension` 和 `two_cusps` 收尾。这段组合没有调用已经证明的原题定理。

## 为什么需要 FLT

这里的 FLT 指 [anthropics/fermats-last-theorem](https://github.com/anthropics/fermats-last-theorem) 中的 Lean 库 `flt_e2e`。本题使用其中关于模曲线、雅可比簇和 Hecke 作用的成果。证明没有把费马大定理的最终结论当作前提。

| 需要的上游结果 | 本项目如何使用 |
| --- | --- |
| [Vélu 商与模多项式](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_ModularCurve_ModularPolynomialData_isRoot_map_j_veluQuotient_j_of_addOrderOf_eq_of_isAlgClosed.lean) | I7 将题目给出的循环子群接到模曲线上的点。 |
| [Eisenstein 商不变元的有限性](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_ModularCurve_eisensteinQuotientInvariantsFiniteAt_heckeModuleBar.lean) | 结合尖点类非零和 Eisenstein 理想的作用，选出同时满足两项条件的 $`t`$。 |
| [整模型及函数域的识别](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_ModularCurve_exists_dRModelPackage_ffPin.lean) 与[两条直线退化时的相对 Picard 理论](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_RelPicard_isLFPSurj_relSubPicPresheaf_algEquivZeroCut_baseChange_of_twoLineDegenerations.lean) | I8 保留无穷远截面的具体公式，在坏纤维上证明所需的开性并建立整延拓。 |

[完整导入索引](docs/FLT-imports.md) 将 **71 个直接导入**逐一对应到本地源文件。部分证明还改写了上游的构造，具体来源和修改见 [第三方说明](THIRD_PARTY.md)。

### 锁定版本

| 组件 | 当前锁定版本 |
| --- | --- |
| Lean | [`leanprover/lean4:v4.33.1`](lean-toolchain) |
| FLT · `flt_e2e` | [`6e837e75355538c7f80bab5b956861e86c4eacc2`](https://github.com/anthropics/fermats-last-theorem/tree/6e837e75355538c7f80bab5b956861e86c4eacc2) |
| Mathlib · 由 FLT 引入 | [`db584cd6d46c92f209a44c0f1c829460d327499d`](https://github.com/leanprover-community/mathlib4/tree/db584cd6d46c92f209a44c0f1c829460d327499d) |

[lakefile.toml](lakefile.toml) 固定 FLT 提交和编译选项，[lake-manifest.json](lake-manifest.json) 记录所有依赖的实际提交。复现时保留这两个文件。库直接引用了上游部分内部实现，切换分支或 Lean 版本后需要重新检查。

### AWS Spot 重新编译与核验 · 2026 年 12 月 26 日

我在 AWS Spot 上重新拉取了[本项目 `064bc794`](https://github.com/CptDaviJones/Hilberts-Tenth-center-manuscripts-mazur-isogeny-odd-integrality/tree/064bc7947dd0fac06a6cc0e8c285fa7c7c78066d)，使用 [Anthropic FLT `6e837e75`](https://github.com/anthropics/fermats-last-theorem/tree/6e837e75355538c7f80bab5b956861e86c4eacc2) 完成了重新编译。构建覆盖本题所需的全部 **10,888 个 FLT 模块**，其中 **10,565 个**为主定理提供了声明。加载各自的依赖后，**全部 117 个本地库模块**均通过 Lean 内核重放。

[123 份构建与核验输入](docs/inputs.sha256)均与受检提交逐字节一致。主定理和另外六项声明只依赖 `propext`、`Classical.choice` 和 `Quot.sound` 三项公理。详见[核验记录](docs/Verification.md)和[检查输出](docs/checks.txt)。

## 构建和核验

在装有 [Elan](https://github.com/leanprover/elan)、Git 和 Python 3 的 Linux 上，从仓库根目录执行以下命令。第一次构建需要联网拉取依赖，建议预留充足磁盘空间。可用 `LEAN_NUM_THREADS` 限制并发。

```sh
lake build
lake env lean Examples.lean
```

默认目标为 `MazurOdd`。如果需要同时核对命题摘要、版本、七项公理报告、证明依赖和本地模块重放，可直接执行下列命令，脚本会先调用构建。

```sh
LEAN_NUM_THREADS=3 python3 scripts/verify.py --closure --replay
```

## 致谢

感谢 [goldbach.tech](https://www.goldbach.tech/) 社群发起这项形式化工作，并为参与者提供交流与核验的平台。感谢 [TianyiPeng](https://github.com/TianyiPeng) 分享 [FLT 仓库](https://github.com/TianyiPeng/fermats-last-theorem)，使本证明得以复用其中关于模曲线、雅可比簇和 Hecke 作用的形式化成果。

本证明主要由 GPT Astra 完成。本 README 文件也由人类和 AI 共同完成。
