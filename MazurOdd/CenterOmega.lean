import MazurOdd.TranslateDiff
import MazurOdd.RationalLift
import MazurOdd.HeckeDual
import Theorems.Thm_ModularCurve_isQExpansionDiffAlong_qExpansionDiffAlong
import Theorems.Thm_ModularCurve_qExpansionDiffAlong_val_eq_diffQExpBar
import Theorems.Thm_ModularCurve_transcendental_coeffEmb_jq
import Theorems.Thm_ModularCurve_finiteDimensional_adjoin_coeffEmb_jq_full
import Theorems.Thm_AlgebraicCurve_finiteDimensional_adjoin_of_transcendental
import Theorems.Thm_KaehlerDifferential_exists_unique_smul_D_of_transcendental

/-! Functoriality of the actual algebraic differential on the geometric
function field under the shift q → q₀ + T. The factor T on both sides
accounts for FLT's convention of logarithmic rather than ordinary derivative. -/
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
open scoped KaehlerDifferential

def zSeries (f : Lat N) : S := PowerSeries.mk (aZ f)

theorem emb_int (f : S) :
    coeffEmb L (asQ f) = HahnSeries.ofPowerSeries ℤ L
      (PowerSeries.map (Int.castRingHom L) f) := by
  ext n
  rw [coeffEmb_coeff,asQ,RingHom.comp_apply,laurentMap_ofPowerSeries]
  rcases le_or_gt 0 n with hn|hn
  · lift n to ℕ using hn
    rw [HahnSeries.ofPowerSeries_apply_coeff,HahnSeries.ofPowerSeries_apply_coeff,
      coeff_map,coeff_map,Int.coe_castRingHom,Int.coe_castRingHom,map_intCast]
  · rw [ofPowerSeries_coeff_of_neg _ hn,ofPowerSeries_coeff_of_neg _ hn,map_zero]

theorem omega_int (f : Lat N) :
    diffQExpBar N (omega N f) = coeffEmb L (asQ (zSeries f)) := by
  rw [emb_int,omega_series]
  congr 1

theorem theta_int (s : S) : thetaL L (coeffEmb L (asQ s)) =
    coeffEmb L (asQ (X * derivative ℤ s)) := by
  rw [emb_int,thetaL_apply,deriv_of_PS,derivative_map,emb_int,map_mul,PowerSeries.map_X,
    map_mul,HahnSeries.ofPowerSeries_X]

theorem diff_basis (w : Omega N) :
    ∃ c : M N, w = c • KaehlerDifferential.D L (M N) (jBar N)⁻¹ := by
  have ht : Transcendental L (jBar N)⁻¹ := fun h =>
    transcendental_coeffEmb_jq L N (IsAlgebraic.inv_iff.mp h)
  let : FiniteDimensional ↥(IntermediateField.adjoin L ({jBar N} : Set (M N))) (M N) :=
    finiteDimensional_adjoin_coeffEmb_jq_full L N
  let : FiniteDimensional ↥(IntermediateField.adjoin L ({(jBar N)⁻¹} : Set (M N))) (M N) :=
    finiteDimensional_adjoin_of_transcendental (jBar N) ht
  exact (KaehlerDifferential.exists_unique_smul_D_of_transcendental L _ ht w).exists

theorem denom_ne : (X * derivative ℤ reciprocal : S) ≠ 0 := by
  apply mul_ne_zero X_ne_zero
  have h := reciprocal_mul
  have h0 := congrArg constantCoeff h
  rw [map_mul,constantCoeff_jNum,mul_one,constantCoeff_X] at h0
  intro he
  have h' := congrArg constantCoeff (congrArg (derivative ℤ) h)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,he,mul_zero,add_zero,map_mul,h0,
    zero_mul,derivative_X,map_one] at h'
  exact zero_ne_one h'

theorem omega_ratio (f : Lat N) {c : M N}
    (hc : omega N f = c • KaehlerDifferential.D L (M N) (jBar N)⁻¹) :
    (c : LaurentSeries L) * coeffEmb L (asQ (X * derivative ℤ reciprocal)) =
      coeffEmb L (asQ (zSeries f)) := by
  have hv : ((jBar N)⁻¹ : M N).val = coeffEmb L (asQ reciprocal) := by
    rw [reciprocal_eq,map_inv₀]
    rfl
  have h := isQExpansionDiffAlong_qExpansionDiffAlong (modularFunctionFieldBar N).val
  rw [← omega_int,hc,← qExpansionDiffAlong_val_eq_diffQExpBar,h.2,h.1]
  change _ = (c : LaurentSeries L) * thetaL L ((jBar N)⁻¹ : M N).val
  rw [hv,theta_int]

def centerAlg (K : Type) [Field K] [CharZero K] [Algebra ℚ_[p] K] [Algebra L K]
    (N : ℕ) [NeZero N] (hq : ‖q‖ < 1) : M N →ₐ[L] LaurentSeries K :=
  { center K N hq with
    commutes' := fun a => by
      rw [HahnSeries.algebraMap_apply',PowerSeries.algebraMap_apply,HahnSeries.ofPowerSeries_C]
      exact center_const (K := K) N hq a }

theorem shifted_diff (hq : ‖q‖ < 1) (f : Lat N) :
    localLS K hq X * qExpansionDiffAlong (centerAlg K N hq) (omega N f) =
      HahnSeries.single (1:ℤ) (1:K) * localLS K hq (zSeries f) := by
  obtain ⟨c,hc⟩ := diff_basis (omega N f)
  have he := transfer (K := K) hq c _ _ denom_ne (omega_ratio f hc)
  have h := isQExpansionDiffAlong_qExpansionDiffAlong (centerAlg K N hq)
  rw [hc,h.2,h.1,thetaL_apply]
  change localLS K hq X * (center K N hq c * (HahnSeries.single (1:ℤ) (1:K) *
    LaurentSeries.derivative K (center K N hq (jBar N)⁻¹))) = _
  rw [center_reciprocal,localLS_deriv,← he,map_mul]
  ring

theorem shifted_hecke (hc : HeckeOperatorsCommuteBar N) (t : HeckeAlg) (hq : ‖q‖ < 1) :
    ∃ U : EndΩ N, Paired N (heckeEvalBar hc t) U ∧
      ∀ f : Lat N, localLS K hq X * qExpansionDiffAlong (centerAlg K N hq) (U (omega N f)) =
        HahnSeries.single (1:ℤ) (1:K) * localLS K hq (zSeries (t • f)) := by
  obtain ⟨U,hU,h⟩ := matched hc t
  exact ⟨U,hU,fun f => by rw [h,shifted_diff]⟩

end CuspDisk.Infinity
