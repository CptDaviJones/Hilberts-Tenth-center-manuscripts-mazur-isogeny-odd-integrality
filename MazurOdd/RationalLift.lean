import MazurOdd.CenterHom
/-! Descent of rational series in a scalar-extended function field.
Project the coefficients by a rational linear functional fixing 1. -/
noncomputable section
namespace CuspDisk.Infinity
open PowerSeries ModularCurve AlgebraicCurve
open AlgebraicCurve.TwoChartIntegralModel
open scoped Classical
variable {N : ℕ} [NeZero N]
open CuspDisk.Shrink StablePlace MazurDescent
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {q : ℤ_[p]}
variable {K : Type} [Field K] [Algebra ℚ_[p] K] [Algebra L K]
variable [CharZero K]

theorem rational_series (r : E) (f : M N) (he : (f : LaurentSeries L) = coeffEmb L r) :
    r ∈ modularFunctionFieldFull N := by
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1:L) ≠ 0)
  have hc (x : ℚ) : φ (algebraMap ℚ L x) = x := by
    rw [← mul_one (algebraMap ℚ L x),← Algebra.smul_def,map_smul,hφ,smul_eq_mul,mul_one]
  let B := modularFunctionFieldFull N
  have hh (t : L ⊗[ℚ] ↥B) : ∃ a : ↥B, ∀ n : ℤ,
      (a : E).coeff n = φ ((baseChangeHom L B t).coeff n) := by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0,fun _ => by simp⟩
    | tmul c g =>
      refine ⟨φ c • g,?_⟩
      intro n
      rw [baseChangeHom_tmul,algebraMap_laurentSeries_eq_single,HahnSeries.coeff_single_mul,sub_zero]
      change φ c * (g:E).coeff n = φ (c * algebraMap ℚ L ((g:E).coeff n))
      rw [mul_comm c,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
    | add x y hx hy =>
      obtain ⟨a,ha⟩ := hx
      obtain ⟨b,hb⟩ := hy
      refine ⟨a+b, fun n => ?_⟩
      change ((a:E)+(b:E)).coeff n = _
      rw [HahnSeries.coeff_add,ha,hb,map_add,HahnSeries.coeff_add,map_add]
  obtain ⟨t,ht⟩ := exists_baseChangeHom_eq L B f.property
  obtain ⟨a,ha⟩ := hh t
  have ea : (a : E) = r := by
    ext n
    rw [ha,ht,he]
    exact hc _
  exact ea ▸ a.property

theorem transfer (hq : ‖q‖ < 1) (f : M N) (s t : S) (ht : t ≠ 0)
    (he : (f : LaurentSeries L) * coeffEmb L (asQ t) = coeffEmb L (asQ s)) :
    center K N hq f * localLS K hq t = localLS K hq s := by
  have h : asQ t ≠ 0 := fun h => ht (asQ_inj (h.trans (map_zero _).symm))
  let r := asQ s / asQ t
  have hr : (f : LaurentSeries L) = coeffEmb L r := by
    unfold r
    rw [map_div₀]
    exact (eq_div_iff ((map_ne_zero _).mpr h)).mpr he
  let a : F N := ⟨r,rational_series _ f hr⟩
  have ha : f = realize a := Subtype.ext hr
  rw [ha]
  exact center_rel hq a s t (div_mul_cancel₀ _ h)

end CuspDisk.Infinity
