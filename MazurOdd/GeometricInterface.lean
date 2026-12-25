import MazurOdd.FiniteDescent
import MazurOdd.Detection

/-! Join the new arithmetic descent to the existing analytic criterion.
All local geometry remains explicit. The tests allow the bad level. -/

namespace MazurDescent
open ModularCurve AlgebraicCurve FLTAudit.Uniform
noncomputable section

variable (N : ℕ) [NeZero N]
local notation "L" => AlgebraicClosure ℚ

/-- The oriented point and the chosen cusp need only have equal degree. -/
def difference (x c : Place L (modularFunctionFieldBar N)) (heq : x.deg = c.deg) :
    JZero N :=
  Pic0.mk ⟨placeDiff N x c, Divisor.mem_degZero.mpr (by
    rw [placeDiff, map_sub, Divisor.degree_single, Divisor.degree_single, heq, sub_self])⟩

omit [NeZero N] in
theorem difference_fixed (x c : Place L (modularFunctionFieldBar N)) (heq : x.deg = c.deg)
    (hx : ∀ σ : L ≃ₐ[ℚ] L, arithmeticGalois (modularFunctionFieldFull N) σ • x = x)
    (hc : ∀ σ : L ≃ₐ[ℚ] L, arithmeticGalois (modularFunctionFieldFull N) σ • c = c) :
    ∀ σ : L ≃ₐ[ℚ] L, σ • difference N x c heq = difference N x c heq := by
  intro σ
  rw [galois_smul_pic0_def, difference, SemilinearAut.pic0_smul_mk]
  apply congrArg Pic0.mk
  apply Subtype.ext
  rw [SemilinearAut.coe_degZeroSMulHom]
  change arithmeticGalois (modularFunctionFieldFull N) σ • placeDiff N x c = placeDiff N x c
  rw [placeDiff, smul_sub, SemilinearAut.smul_single, SemilinearAut.smul_single, hx σ, hc σ]

/-- Only one rational quotient class is used. Galois fixedness of the
class suffices, without fixedness of its lift or the choice of a prime q. -/
theorem exclude_normalized (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : 2 < ℓ)
    (M : Module HeckeAlg (JZero N)) (hf : EisensteinQuotientInvariantsFiniteAt N M)
    (D : JZero N)
    (hr : eisensteinQuotientMk N M D ∈ eisensteinQuotientRational N M) :
    letI := M
    (∀ t, eisensteinEval N t = 1 → Nonempty (Expansion N ℓ D t)) → False := by
  let := M
  intro hgeo
  obtain ⟨hm,h⟩ := finite_exponent N M hf
  obtain ⟨t,ht,htD⟩ := lift_exponent N M D _ (h _ hr)
  exact no_torsion hℓ (hgeo t ht).some
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_,hm,htD⟩)

/-- The criterion needs only operators that act nontrivially and
fix the cuspidal class, with Eisenstein evaluation exactly one. -/
theorem exclude_difference (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : 2 < ℓ)
    (x c : Place L (modularFunctionFieldBar N)) (heq : x.deg = c.deg)
    (hx : ∀ σ : L ≃ₐ[ℚ] L, arithmeticGalois (modularFunctionFieldFull N) σ • x = x)
    (hc : ∀ σ : L ≃ₐ[ℚ] L, arithmeticGalois (modularFunctionFieldFull N) σ • c = c)
    (hcomm : HeckeOperatorsCommuteBar N)
    (hf : EisensteinQuotientInvariantsFiniteAt N (heckeModuleBar N))
    (hC : cuspidalClass N ≠ 0) :
    letI := heckeModuleBar N
    (∀ i ∈ eisensteinIdeal N, i • cuspidalClass N = 0) →
    (∀ t, eisensteinEval N t = 1 → heckeEvalBar hcomm t ≠ 0 →
      heckeEvalBar hcomm t (cuspidalClass N) = cuspidalClass N →
      Nonempty (Expansion N ℓ (difference N x c heq) t)) → False := by
  let := heckeModuleBar N
  intro hi hgeo
  obtain ⟨t,ht,hne,hfix,hfin⟩ := fixes_cusp_descent N hcomm hf hC _
    (difference_fixed N x c heq hx hc) hi
  rw [← heckeModuleBar_smul_def hcomm] at hfin
  exact no_torsion hℓ (hgeo t ht hne hfix).some hfin

end
end MazurDescent
