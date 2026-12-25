import MazurOdd.IntegralChart
import MazurOdd.Primitive
/-! Change the center of the integral q-disk from 0 to a small q.
The inverse translation exists on the whole power series ring. -/
noncomputable section
namespace CuspDisk.Infinity
open PowerSeries ModularCurve AlgebraicCurve
open AlgebraicCurve.TwoChartIntegralModel
open scoped Classical
variable {N : ℕ} [NeZero N]
open CuspDisk.Shrink PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {q : ℤ_[p]}
local instance : IsLinearTopology ℤ_[p] ℤ_[p] := linear_padic

theorem can_translate (hq : ‖q‖ < 1) : HasEval (C q + X : PS p) :=
  HasEval.add (HasEval.map continuous_C
    (show HasEval q from tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq))
    (isTopologicallyNilpotent_of_constantCoeff_zero (by simp))

def translate (hq : ‖q‖ < 1) : PS p →ₐ[ℤ_[p]] PS p :=
  PowerSeries.aeval (can_translate hq)

theorem translate_X (hq : ‖q‖ < 1) : translate hq X = C q + X := by
  rw [translate,coe_aeval,eval₂_X]

theorem translate_C (hq : ‖q‖ < 1) (b : ℤ_[p]) : translate hq (C b) = C b :=
  (translate hq).commutes b

theorem translate_inverse (hq : ‖q‖ < 1) :
    (translate (q := -q) (by rwa [norm_neg])).comp (translate hq) = AlgHom.id ℤ_[p] (PS p) := by
  let f := (translate (q := -q) (by rwa [norm_neg])).comp (translate hq)
  have he : f X = X := by
    rw [AlgHom.comp_apply,translate_X,map_add,translate_C,translate_X,map_neg,← add_assoc,
      add_neg_cancel,zero_add]
  have hc : Continuous f :=
    (continuous_aeval (can_translate (q := -q) (by rwa [norm_neg]))).comp
      (continuous_aeval (can_translate hq))
  have hi : Continuous (AlgHom.id ℤ_[p] (PS p)) := continuous_id
  change f = _
  rw [← aeval_unique hc,← aeval_unique hi]
  congr 1

theorem translate_inj (hq : ‖q‖ < 1) : Function.Injective (translate hq) :=
  Function.LeftInverse.injective (g := translate (q := -q) (by rwa [norm_neg]))
    (fun x => DFunLike.congr_fun (translate_inverse hq) x)

def shifted (hq : ‖q‖ < 1) : S →+* PS p :=
  (translate hq).toRingHom.comp (PowerSeries.map (Int.castRingHom ℤ_[p]))

theorem shifted_inj (hq : ‖q‖ < 1) : Function.Injective (shifted hq) :=
  (translate_inj hq).comp (PowerSeries.map_injective _ (show Function.Injective
    (Int.castRingHom ℤ_[p]) from Int.cast_injective))

theorem shifted_X (hq : ‖q‖ < 1) : shifted hq X = C q + X := by
  rw [shifted,RingHom.comp_apply,PowerSeries.map_X]
  exact translate_X hq

theorem shifted_zero (hq : ‖q‖ < 1) (f : S) : constantCoeff (shifted hq f) = ev hq f := by
  have he : constantCoeff.comp (shifted hq) = ev hq := by
    apply hom_eq <;> simp [shifted_X,hq]
  exact DFunLike.congr_fun he f

def reciprocal : S := (inv_j).choose
theorem reciprocal_eq : asQ reciprocal = jq⁻¹ := inv_j.choose_spec
theorem reciprocal_mul : reciprocal * jNum = X := by
  apply asQ_inj
  rw [map_mul,reciprocal_eq,← jq_mul_X,inv_mul_cancel_left₀ jq_ne_zero]

theorem shifted_reciprocal (hq : ‖q‖ < 1) :
    coeff 1 (shifted hq reciprocal) ≠ 0 := by
  have h := congrArg (shifted hq) reciprocal_mul
  rw [map_mul,shifted_X] at h
  have h' := congrArg (coeff 1) h
  rw [coeff_one_mul,map_add,coeff_C,coeff_X] at h'
  have hu : IsUnit jNum := isUnit_iff_constantCoeff.mpr (by simp)
  have h0 := congrArg constantCoeff h
  rw [map_mul,map_add,constantCoeff_C,constantCoeff_X,add_zero] at h0
  intro hz
  simp [hz] at h'
  have hw : IsUnit (constantCoeff (shifted hq reciprocal)) :=
    IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h')
  have : IsUnit q := h0 ▸ hw.mul ((hu.map (shifted hq)).map constantCoeff)
  exact hq.ne (PadicInt.isUnit_iff.mp this)

end CuspDisk.Infinity
