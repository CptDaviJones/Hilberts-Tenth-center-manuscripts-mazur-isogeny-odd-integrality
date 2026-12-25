# Odd integrality of the j-invariant for prime-degree isogenies

[简体中文](README.zh-CN.md) · [Lean entry point](MazurOdd.lean) · [Examples](Examples.lean) · [FLT imports](docs/FLT-imports.md) · [Verification record](docs/Verification.md)

This repository proves [goldbach.tech](https://www.goldbach.tech/) task [L-center-manuscripts-mazur-isogeny-odd-integrality](https://www.goldbach.tech/api/v1/tasks/L-center-manuscripts-mazur-isogeny-odd-integrality) in Lean 4. The proof can be checked in the standalone Lake environment pinned below. **It has not been submitted to or accepted by [goldbach.tech](https://www.goldbach.tech/).**

## Statement

Let $`E/\mathbb{Q}`$ be an elliptic curve. Suppose $`Q\in E(\overline{\mathbb{Q}})`$ has prime order $`N`$, with $`N=11`$ or $`N\geq17`$. Assume that each $`\sigma\in\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})`$ takes $`Q`$ to a multiple of $`Q`$. This says that the cyclic subgroup $`\langle Q\rangle`$ is Galois-stable. Its generator need not be rational.

Then $`p\nmid\mathrm{den}(j(E))`$ for every odd prime $`p`$. Equivalently, $`j(E)\in\mathbb{Z}[1/2]`$. **This includes $`p=N`$** and allows a power of 2 in the denominator.

### Why is $`N=13`$ excluded?

The condition $`N=11`$ or $`N\geq17`$ comes from the original goldbach.tech task. Its Lean statement requires `(addOrderOf Q).Prime` and explicitly assumes `addOrderOf Q = 11 ∨ 17 ≤ addOrderOf Q`. For prime $`N`$, this is equivalent to the condition $`N=11`$ or $`N>13`$ in Theorem 1 of Mazur's paper. Mazur proves that $`j(E)`$ is an integer. The goldbach.tech task asks for integrality at every odd prime. [Original goldbach.tech task](https://www.goldbach.tech/api/v1/tasks/L-center-manuscripts-mazur-isogeny-odd-integrality) · [Mazur, *Rational isogenies of prime degree*](https://www.math.columbia.edu/~goldfeld/Mazur-Goldfeld1978.pdf)

At $`N=13`$, the modular curve $`X_0(13)`$ has genus zero and its Jacobian $`J_0(13)`$ is trivial, so the cuspidal class $`C=[0-\infty]`$ vanishes. The proof below needs $`C\ne0`$ to derive a contradiction from $`tC=C`$ and $`tC=0`$.

```lean
import MazurOdd

#check Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality
#print axioms Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality
```

[Examples.lean](Examples.lean) imports just the library entry point. It reconstructs the argument and derives four consequences. `level_not_dvd_den` takes $`p=N`$, and `j_den_power_of_two` shows that the denominator is a nonnegative power of 2. `rational_odd` and `five_integral` give specializations to rational points and to the prime 5.

## Proof roadmap

Suppose an odd prime $`p`$ divides the denominator of $`j(E)`$. The proof constructs a Hecke operator $`t`$ that fixes a nonzero cuspidal class $`C`$. Local integration forces **the same operator** to annihilate $`C`$. I7, I8 and I9 below are the project's labels for the three local steps.

```mermaid
flowchart TD
    A["Original goldbach.tech statement"]
    A --> B["Galois-stable cyclic subgroup"]
    B --> C["Construct the modular point x"]
    C --> D["Assume j has a pole at an odd prime p"]
    D --> E["Finite rational invariants of the Eisenstein quotient"]
    E --> F["Choose t with tD torsion and tC = C ≠ 0"]
    F --> G["Two routes to a contradiction"]
    G --> H["A. Classical Mazur argument"]
    H --> I["Torsion-free reduction kernel"]
    I --> J["Formal immersion at the cusp"]
    J --> K["Section rigidity forces x = ∞"]
    G --> L["B. Local integration (used here)"]
    L --> M["Hecke action and differential expansions"]
    M --> N["Integral arc and integration at the cusp"]
    N --> O["If tD is torsion, then tC = 0"]
    K --> P["Contradiction"]
    P --> Q["Integrality of j at every odd prime"]
    Q -.-> R["goldbach.tech submission (pending)"]
    O --> P
    click A href "https://www.goldbach.tech/"
    click R href "https://www.goldbach.tech/"
    classDef selected fill:#ddf4e4,stroke:#27824b,color:#143e25
    class L,M,N,O selected
```

Here $`D=[x-\infty]`$ and $`C=[0-\infty]`$. Both routes use the same torsion statement from the Eisenstein quotient. They differ in how they derive a contradiction.

**Why use local integration?** The classical Mazur argument requires a map on an integral model, a proof of formal immersion at the cusp and a section rigidity argument forcing $`x=\infty`$. When we chose the route, we lacked the Lean lemmas connecting these steps. At the bad prime $`p=N`$, we would also have needed to place $`tD`$ in a reduction kernel with suitable coordinates and establish torsion-freeness there.

Local integration uses the torsion of $`tD`$ directly. I8 constructs an integral arc even at $`p=N`$. In I9, vanishing integrals and the Hecke action force $`tC=0`$, contradicting $`tC=C\ne0`$. This closes the proof without a separate formal immersion or section rigidity argument.

### 1. I7 obtains a cusp parameter from the given isogeny

[ActualPole.lean](MazurOdd/ActualPole.lean) relates the Vélu quotient to the modular polynomial. The theorems `actual_parameter` in [DiskPoint.lean](MazurOdd/DiskPoint.lean) and `point_native` in [DiskBridge.lean](MazurOdd/DiskBridge.lean) give a rational point $`x`$ on $`X_0(N)`$ and a parameter $`0\ne q\in p\mathbb{Z}_p`$. With the orientation chosen by pole order, $`j(q),j(q^N)`$ are the two $`j`$-invariants of $`E`$ and $`E/\langle Q\rangle`$.

Write $`D=[x-\infty]`$ and $`C=[0-\infty]`$ in $`J_0(N)`$. Rationality makes $`D`$ Galois-fixed.

### 2. Arithmetic descent selects the Hecke operator

In [FLTEntry.lean](MazurOdd/FLTEntry.lean), `arithmetic_descent` applies FLT's finiteness theorem for the rational invariants of the Eisenstein quotient. Thus the image of $`D`$ in the quotient has finite order. The lemma `fixes_cusp_descent` in [FiniteDescent.lean](MazurOdd/FiniteDescent.lean) lifts this conclusion to the Jacobian. It produces $`t`$ with Eisenstein evaluation 1 such that

$$
tC=C\ne0,\qquad \exists m\in\mathbb{Z}_{>0},\quad m(tD)=0.
$$

The argument only needs $`tD`$ to be torsion. It imposes no such condition on $`D`$. Quotient finiteness supplies the necessary arithmetic input, so this proof does not require a separate single-layer Kummer estimate.

### 3. I8 extends the Abel–Jacobi point over the integral disk

The theorem `pinned` in [CurvePin.lean](MazurOdd/CurvePin.lean) identifies the specialization of a single generic Abel–Jacobi point $`y`$ at every place $`w`$ with $`[w-\infty]`$. The next step extends $`y`$ over the integral formal disk at infinity.

- [GraphPair](MazurOdd/GraphPair.lean) and [GraphFibre](MazurOdd/GraphFibre.lean) construct the line bundle for the difference between the graphs of the moving and fixed sections. Its restriction to the fibre is trivial where the sections coincide.
- **[BadOpen.lean](MazurOdd/BadOpen.lean) handles bad reduction at $`p=N`$.** The theorem `bad_open` treats smooth fibres and degenerations to two lines as separate strata. Using `I.hbadV5`, it proves openness of the locus where the fibrewise line bundle is algebraically equivalent to zero. This lets [`near_graph`](MazurOdd/BaseGraph.lean) and [`near_aj`](MazurOdd/NearAJ.lean) work with the identity component of the relative Picard scheme near the cusp.
- [`integral_exists`](MazurOdd/IntegralAJ.lean) and [`uniform_stalk`](MazurOdd/StalkAJ.lean) carry this construction to the local ring at the cusp. By [`denom_unit`](MazurOdd/AtCuspPrime.lean) and [`stalk_regular`](MazurOdd/IntegralConclusion.lean), each of finitely many coordinates can be written as a fraction whose denominator expands with unit constant coefficient. This is [`RegularAtOrigin`](MazurOdd/LocalRegular.lean).
- `clean_of_regular` excludes $`p`$ from the denominators of every positive-degree coefficient. The [coordinate criterion](MazurOdd/FinalCriterion.lean) gives an extension over $`\mathbb{Z}_p[[q]]`$. Then [`arc_of_extension`](MazurOdd/DiskExtension.lean) yields an integral arc from zero to $`D`$, comparing endpoints after scalar extension.

[`bad_reduction_extension`](MazurOdd/MazurIsogenyOddIntegrality.lean) exposes the $`p=N`$ case as a separate theorem. The stronger `uniform_extension` allows the model to be fixed before choosing the prime and local coordinates.

### 4. I9 uses local integration and the other cusp

In [ActualHecke.lean](MazurOdd/ActualHecke.lean), `Pin.traces` and `Pin.zero` give compatibility with Hecke operators and specialization at the cusp 0. Applying $`t`$ to the arc makes its endpoint $`tD`$ torsion. The lemma [`point_torsion`](MazurOdd/PointZero.lean) multiplies the arc by the order of the endpoint to get a loop, then cancels this factor in characteristic zero. The relevant integrals therefore vanish even if $`p`$ divides the torsion order.

If the logarithmic derivative had a nonzero positive-index coefficient, [`exists_primeWord_tsum_ne_zero`](MazurOdd/CuspPrime.lean) would give a sequence of prime Hecke operators with nonzero integral. This is where $`p>2`$ matters. The lemmas `word_integral`, `rigid_arc` and `rigid_generic` in [RigidArc.lean](MazurOdd/RigidArc.lean) thus force $`ty=0`$. Specializing at the other cusp, `fixes_specialization` in [TwoCusps.lean](MazurOdd/TwoCusps.lean) gives $`tC=0`$, contradicting step 2. The theorem `two_cusps` closes the argument.

### 5. Following the main proof in Lean

The [public entry point](MazurOdd.lean) uses [`mazur_isogeny_odd_integrality`](MazurOdd/MazurIsogenyOddIntegrality.lean). The [underlying proof](MazurOdd/IntegralConclusion.lean) supplies `regular_at_origin` to the following chain of criteria.

```text
from_local_regular → from_denominators → from_coefficients
→ from_model_extension → from_extension → no_pole_of_extension → two_cusps
```

For a compact reconstruction, start with [two theorems in Examples.lean](Examples.lean#L16-L32). The proof of `via_actual_kernel` constructs the parameter from the original hypotheses. The proof of `exclude_parameter` then combines `uniform_extension` and `two_cusps`. Neither calls the final theorem.

## Why FLT is a dependency

FLT here means the Lean package `flt_e2e` in [anthropics/fermats-last-theorem](https://github.com/anthropics/fermats-last-theorem). We use its results on modular curves, Jacobians and Hecke actions. The proof does not assume the conclusion of Fermat's Last Theorem.

| Upstream result | Role in this proof |
| --- | --- |
| [Vélu quotient and modular polynomial](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_ModularCurve_ModularPolynomialData_isRoot_map_j_veluQuotient_j_of_addOrderOf_eq_of_isAlgClosed.lean) | I7 relates the given cyclic subgroup to a point on the modular curve. |
| [Finiteness of Eisenstein quotient invariants](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_ModularCurve_eisensteinQuotientInvariantsFiniteAt_heckeModuleBar.lean) | Together with nonvanishing of the cuspidal class and the Eisenstein ideal action, this gives a single $`t`$ with both required properties. |
| [Integral model and function field identification](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_ModularCurve_exists_dRModelPackage_ffPin.lean) and [relative Picard theory for two-line degenerations](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_RelPicard_isLFPSurj_relSubPicPresheaf_algEquivZeroCut_baseChange_of_twoLineDegenerations.lean) | I8 retains the formula for the infinity section and proves the openness needed for integral extension on the bad fibre. |

The [import index](docs/FLT-imports.md) maps **71 direct FLT imports** to the local files using them. Several proofs also adapt upstream constructions. [Third-party notes](THIRD_PARTY.md) identify their sources and changes.

### Pinned versions

| Component | Current pin |
| --- | --- |
| Lean | [`leanprover/lean4:v4.33.1`](lean-toolchain) |
| FLT · `flt_e2e` | [`6e837e75355538c7f80bab5b956861e86c4eacc2`](https://github.com/anthropics/fermats-last-theorem/tree/6e837e75355538c7f80bab5b956861e86c4eacc2) |
| Mathlib · inherited from FLT | [`db584cd6d46c92f209a44c0f1c829460d327499d`](https://github.com/leanprover-community/mathlib4/tree/db584cd6d46c92f209a44c0f1c829460d327499d) |

[lakefile.toml](lakefile.toml) pins FLT and the build options. [lake-manifest.json](lake-manifest.json) records the resolved revisions of all dependencies. Keep both files when reproducing the build. The library refers to some internal upstream declarations, so changes of revision or Lean version require verification.

### Dependency change and verification scope

Using [TianyiPeng `9e5f05a1`](https://github.com/TianyiPeng/fermats-last-theorem/tree/9e5f05a13048588eeef806e16f4cb2161801bc8a), I compiled all **10,888 FLT modules** required by this project on AWS Spot. The initial build covered 10,866 modules, and subsequent builds added 22. I then reused the dependency cache to build and replay the 117 local library modules and checked the examples separately. Tracing the main theorem’s proof terms identified **10,565 FLT modules** that supplied declarations.

After switching to Anthropic `6e837e75`, I traced the 71 direct imports locally. All 10,888 source paths, Git blob IDs, sizes and SHA-256 digests matched the previous build’s source manifest. Both upstream revisions have identical Lake configuration, lockfiles and Lean toolchain specifications. The switch was checked locally at the source and configuration level. The compilation and kernel replay records refer to the earlier TianyiPeng build and cover this project and its dependencies. See the [verification record](docs/Verification.md).

## Build and verification

On Linux with [Elan](https://github.com/leanprover/elan), Git and Python 3, run the following from the repository root. The first build needs network access and substantial disk space. Set `LEAN_NUM_THREADS` to limit concurrency.

```sh
lake build
lake env lean Examples.lean
```

The default target is `MazurOdd`. For a build that also checks the statement digest, versions, seven axiom reports, proof dependencies and local module replay, run the following command.

```sh
LEAN_NUM_THREADS=3 python3 scripts/verify.py --closure --replay
```

## Acknowledgments

I thank the [goldbach.tech](https://www.goldbach.tech/) community for organizing this formalization effort and providing a forum for discussion and verification. I also thank [TianyiPeng](https://github.com/TianyiPeng) for sharing the [FLT repository](https://github.com/TianyiPeng/fermats-last-theorem), which made it possible to build on formalized results about modular curves, Jacobians and Hecke actions.

This proof was developed primarily by GPT Astra. This README was also written collaboratively by humans and AI.
