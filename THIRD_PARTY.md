# Third-party sources · 第三方来源

This project depends on [anthropics/fermats-last-theorem at `6e837e75`](https://github.com/anthropics/fermats-last-theorem/tree/6e837e75355538c7f80bab5b956861e86c4eacc2), package `flt_e2e`. The pinned project carries the notice **Copyright 2026 Anthropic, PBC**. Its [Apache License 2.0](third_party/FLT/LICENSE), [NOTICE](third_party/FLT/NOTICE) and [file-level attribution](third_party/FLT/ATTRIBUTION.md) are preserved here. Paths inside those three files refer to that upstream distribution.

本项目使用上述固定版本的 FLT。`third_party/FLT/` 保留了上游的许可、版权声明和逐文件来源说明，其中的路径相对于上游仓库。下表区分改写过的证明、沿用的接口和参考过的计算。各源文件另有对应说明。其他直接导入见 [FLT 导入索引](docs/FLT-imports.md)。

## Local adaptations and references · 本地改写与参考

| Local files · 本地文件 | Upstream source · 上游来源 | Local use or change · 用途或修改 |
| --- | --- | --- |
| [StablePlace](MazurOdd/StablePlace.lean) | [Vélu moduli point](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_ModularCurve_moduliPointExists_jQuotVelu_of_mult_two.lean) | Specializes to one level and derives Galois invariance from a stable kernel. 固定级别，从稳定核推出 Galois 不变性。 |
| [PrimeShape](MazurOdd/PrimeShape.lean) | [Degree at prime level](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_ModularCurve_dedekindPsi_prime.lean) | Uses the degree calculation in a bound for the symmetric remainder. 将次数计算用于对称余项的估计。 |
| [PoleBound](MazurOdd/PoleBound.lean) | [Valuation above a prime](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_ValuationSubring_exists_liesOverPrime_algebraicClosure_rat.lean) | Adapts the existence argument and adds a denominator estimate. 改写存在性步骤，补充分母估计。 |
| [SinglePrime](MazurOdd/SinglePrime.lean) and [ActualPoleCore](MazurOdd/ActualPoleCore.lean) | [Mazur interfaces](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_ModularCurve_MazurStepThreeInputs.lean) and [the five results imported here](MazurOdd/ActualPole.lean) | Uses specialized interfaces for the abstract argument and supplies their concrete instances. 将接口特化，并在本项目中给出实例。 |
| [AJModel](MazurOdd/AJModel.lean) and [IntegralAJ](MazurOdd/IntegralAJ.lean) | [Identity component](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_ModularCurve_nonempty_jZeroNeronIdentityComponentGood.lean) and [assembly from a model](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_ModularCurve_nonempty_jZeroNeronIdentityComponentGood_of_dRModelPackage_of_ffPin.lean) | Retains the Abel–Jacobi map, its specialization and its integral point on the same model. 在同一模型上保留映射、特化和整点。 |
| [MarkedCert](MazurOdd/MarkedCert.lean) | [Model construction](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_ModularCurve_exists_dRModelPackage_ffPin.lean) | Keeps the formula for the infinity section. 保留无穷远截面公式。 |
| [BadOpen](MazurOdd/BadOpen.lean) | [Two-line degeneration](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_RelPicard_isLFPSurj_relSubPicPresheaf_algEquivZeroCut_baseChange_of_twoLineDegenerations.lean) | Specializes the openness argument to the two strata used here. 特化到本题的两层开性证明。 |
| [BaseGraph](MazurOdd/BaseGraph.lean) | [Algebraic equivalence in the relative Picard scheme](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_AlgebraicGeometry_RelPicardAlgEquivZeroCut.lean) | Applies the pullback calculation over a local base. 在局部底概形上改写拉回计算。 |
| [DescendGraph](MazurOdd/DescendGraph.lean) | [Poincaré line bundle and Abel–Jacobi base change](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_RelPicard_nonempty_poincare_pullbackAlong_iso_lineBundle_tensor_idealModule_of_abelJacobi_baseChange.lean) | Compares on the original pullback over the integral curve. 回到整曲线的原始拉回上比较。 |

The original adaptations and the first Spot build used [TianyiPeng 9e5f05a1](https://github.com/TianyiPeng/fermats-last-theorem/tree/9e5f05a13048588eeef806e16f4cb2161801bc8a). The Lean source comments preserve that provenance. The [current Anthropic dependency](https://github.com/anthropics/fermats-last-theorem/tree/6e837e75355538c7f80bab5b956861e86c4eacc2) has identical Git trees for Definitions, P2M and Theorems, and identical Lake configuration, toolchain and attribution files. The [December 26 rebuild](docs/Verification.md) used the Anthropic repository.

本项目最初参考 TianyiPeng 版本改写证明，首次在 Spot 上编译时使用的也是该版本。Lean 文件中的来源注释保留了这一记录。当前 Anthropic 版本的三个源码目录、构建配置、工具链和署名文件与当时一致。[12 月 26 日的重新编译](docs/Verification.md)使用了 Anthropic 仓库。

The upstream notices apply to their respective material. No separate license for original contributions has been selected in this review copy.

本审阅稿保留引入材料原有的许可，尚未为本项目新增内容选择发布许可证。
