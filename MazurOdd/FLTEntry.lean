import MazurOdd.FiniteDescent
import Theorems.Thm_ModularCurve_eisensteinQuotientInvariantsFiniteAt_heckeModuleBar
import Theorems.Thm_ModularCurve_heckeOperatorsCommuteBar
import Theorems.Thm_ModularCurve_cuspidalClass_ne_zero
import Theorems.Thm_ModularCurve_eisensteinIdeal_smul_cuspidalClass_heckeModuleBar

/-! Entry for TianyiPeng/fermats-last-theorem, revision
9e5f05a13048588eeef806e16f4cb2161801bc8a.
TwoCusps combines this arithmetic result with the geometric argument. -/

namespace MazurDescent
open ModularCurve AlgebraicCurve
noncomputable section

theorem arithmetic_descent (N : ℕ) [Fact N.Prime] (hN : N = 11 ∨ 17 ≤ N)
    (D : JZero N) (hD : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, σ • D = D) :
    let hc := heckeOperatorsCommuteBar N
    IsOfFinAddOrder (eisensteinQuotientMk N (heckeModuleBar N) D) ∧
    ∃ t : HeckeAlg, eisensteinEval N t = 1 ∧ heckeEvalBar hc t ≠ 0 ∧
      heckeEvalBar hc t (cuspidalClass N) = cuspidalClass N ∧
      IsOfFinAddOrder (heckeEvalBar hc t D) := by
  intro hc
  have hp : N ∉ ({2,3,5,7,13} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hf := eisensteinQuotientInvariantsFiniteAt_heckeModuleBar N hc
  exact ⟨fixed_torsion N (heckeModuleBar N) hf D hD,
    fixes_cusp_descent N hc hf (cuspidalClass_ne_zero N hp) D hD
      (eisensteinIdeal_smul_cuspidalClass_heckeModuleBar N hc)⟩

end
end MazurDescent
