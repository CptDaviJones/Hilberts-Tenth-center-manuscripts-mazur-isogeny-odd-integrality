import MazurOdd.Shift
import MazurOdd.DiskPoint
import Theorems.Thm_ModularCurve_exists_place_of_ringHom_laurentSeries
/-! Change of centre on the entire geometric function field. -/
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

def chart (N : ℕ) [NeZero N] : InfRing N →+* S := (chart_exists N).choose
theorem chart_spec (f : InfRing N) : asQ (chart N f) = ((f : F N) : E) :=
  (chart_exists N).choose_spec f

def ratio (N : ℕ) [NeZero N] : F N →+* Fr :=
  (lift_through embedFr embedFr.injective (modularFunctionFieldFull N).toSubfield.subtype
    (in_fr (N := N))).choose
theorem ratio_spec (f : F N) : embedFr (ratio N f) = (f : E) :=
  (lift_through embedFr embedFr.injective (modularFunctionFieldFull N).toSubfield.subtype
    (in_fr (N := N))).choose_spec f

def realize (f : F N) : M N :=
  ⟨coeffEmb L f,coeffEmb_mem_laurentBaseChange L f.2⟩

def scalar (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra ℚ_[p] K] : ℤ_[p] →+* K :=
  (algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])
theorem scalar_inj (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra ℚ_[p] K] :
    Function.Injective (scalar p K) :=
  (algebraMap ℚ_[p] K).injective.comp (fun _ _ h => Subtype.ext h)

def localPS (K : Type) [Field K] [Algebra ℚ_[p] K] (hq : ‖q‖ < 1) :
    S →+* PowerSeries K := (PowerSeries.map (scalar p K)).comp (shifted hq)

def localLS (K : Type) [Field K] [Algebra ℚ_[p] K] (hq : ‖q‖ < 1) :
    S →+* LaurentSeries K := (HahnSeries.ofPowerSeries ℤ K).comp (localPS K hq)

theorem local_inj (K : Type) [Field K] [Algebra ℚ_[p] K] (hq : ‖q‖ < 1) :
    Function.Injective (localLS K hq) :=
  by
    intro f g h
    apply shifted_inj hq
    apply PowerSeries.map_injective _ (scalar_inj p K)
    exact HahnSeries.ofPowerSeries_injective (Γ := ℤ) h

theorem local_constant (hq : ‖q‖ < 1) (f : S) :
    constantCoeff (localPS K hq f) = scalar p K (ev hq f) := by
  rw [localPS,RingHom.comp_apply,← coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff,shifted_zero]

def rationalLS (K : Type) [Field K] [Algebra ℚ_[p] K] (N : ℕ) [NeZero N] (hq : ‖q‖ < 1) :
    F N →+* LaurentSeries K := (IsFractionRing.lift (local_inj K hq)).comp (ratio N)

variable [CharZero K]
def center (K : Type) [Field K] [CharZero K] [Algebra ℚ_[p] K] [Algebra L K] (N : ℕ) [NeZero N]
    (hq : ‖q‖ < 1) : M N →+* LaurentSeries K :=
  let c : L →+* LaurentSeries K := (HahnSeries.C).comp (algebraMap L K)
  (Algebra.TensorProduct.productMap c.toRatAlgHom (rationalLS K N hq).toRatAlgHom).toRingHom.comp
      (baseChangeEquiv L (modularFunctionFieldFull N)).symm.toRingEquiv.toRingHom

theorem center_base (hq : ‖q‖ < 1) (f : F N) :
    center K N hq (realize f) = rationalLS K N hq f := by
  unfold center
  let c : L →+* LaurentSeries K := (HahnSeries.C).comp (algebraMap L K)
  change Algebra.TensorProduct.productMap c.toRatAlgHom (rationalLS K N hq).toRatAlgHom
    ((baseChangeEquiv L (modularFunctionFieldFull N)).symm (realize f)) = _
  rw [realize,baseChangeEquiv_symm_coeffEmb,Algebra.TensorProduct.productMap_apply_tmul,map_one,one_mul]
  rfl

theorem center_const (N : ℕ) [NeZero N] (hq : ‖q‖ < 1) (a : L) :
    center K N hq (algebraMap L (M N) a) = HahnSeries.C (algebraMap L K a) := by
  unfold center
  let c : L →+* LaurentSeries K := (HahnSeries.C).comp (algebraMap L K)
  change Algebra.TensorProduct.productMap c.toRatAlgHom (rationalLS K N hq).toRatAlgHom
    ((baseChangeEquiv L (modularFunctionFieldFull N)).symm (algebraMap L (M N) a)) = _
  rw [AlgEquiv.commutes]
  change Algebra.TensorProduct.productMap c.toRatAlgHom (rationalLS K N hq).toRatAlgHom (a ⊗ₜ[ℚ] (1 : F N)) = _
  rw [Algebra.TensorProduct.productMap_apply_tmul,map_one,mul_one]
  rfl

theorem center_rel (hq : ‖q‖ < 1) (f : F N) (s t : S) (he : (f:E) * asQ t = asQ s) :
    center K N hq (realize f) * localLS K hq t = localLS K hq s := by
  have hh : ratio N f * algebraMap S Fr t = algebraMap S Fr s := by
    apply embedFr.injective
    rw [map_mul,ratio_spec,embed_map,embed_map,he]
  have h := congrArg (IsFractionRing.lift (K := Fr) (local_inj K hq)) hh
  rw [map_mul,IsFractionRing.lift_algebraMap,IsFractionRing.lift_algebraMap] at h
  rw [center_base]
  exact h

theorem center_chart (hq : ‖q‖ < 1) (f : InfRing N) :
    center K N hq (realize (f : F N)) = localLS K hq (chart N f) := by
  simpa only [map_one,mul_one] using center_rel (K := K) hq (f:F N) (chart N f) 1
    (by rw [map_one,mul_one,chart_spec])

theorem center_reciprocal (N : ℕ) [NeZero N] (hq : ‖q‖ < 1) :
    center K N hq (jBar N)⁻¹ = localLS K hq reciprocal := by
  have hi : (jBar N)⁻¹ = realize ((IgusaScheme.jFull N)⁻¹) := by
    apply Subtype.ext
    exact (map_inv₀ (coeffEmb L) jq).symm
  rw [hi]
  simpa only [map_one,mul_one] using center_rel (K := K) hq (IgusaScheme.jFull N)⁻¹ reciprocal 1
    (by rw [map_one,mul_one,reciprocal_eq];rfl)

end CuspDisk.Infinity
