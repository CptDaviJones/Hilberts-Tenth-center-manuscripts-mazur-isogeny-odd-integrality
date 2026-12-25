import MazurOdd.CenterHom
/-! The derivative commutes with the integral change of centre. -/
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
open Filter Topology

theorem derivative_continuous (p : ℕ) [Fact p.Prime] :
    Continuous (PowerSeries.derivative ℤ_[p]) := by
  apply continuous_iff_continuousAt.mpr
  intro f
  unfold ContinuousAt
  rw [tendsto_iff_coeff_tendsto]
  intro n
  simp only [coeff_derivative]
  exact ((continuous_coeff ℤ_[p] (n+1)).tendsto f).mul_const _

theorem translate_deriv_poly (hq : ‖q‖ < 1) (f : Polynomial ℤ_[p]) :
    derivative ℤ_[p] (translate hq (f : PS p)) =
      translate hq (derivative ℤ_[p] (f : PS p)) := by
  induction f using Polynomial.induction_on' with
  | add x y hx hy =>
    rw [Polynomial.coe_add,map_add,map_add,map_add,map_add,hx,hy]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coe_mul,Polynomial.coe_pow,
      Polynomial.coe_X,Polynomial.coe_C,map_mul,translate_C,map_pow,
      Derivation.leibniz,Derivation.leibniz,derivative_C,smul_zero,smul_zero,
      add_zero,add_zero,smul_eq_mul,smul_eq_mul,map_mul,translate_C,derivative_pow,
      derivative_pow,translate_X,map_mul,map_mul,map_pow,map_natCast,translate_X,
      map_add,derivative_C,derivative_X,zero_add,map_one]

theorem translate_deriv (hq : ‖q‖ < 1) (f : PS p) :
    derivative ℤ_[p] (translate hq f) = translate hq (derivative ℤ_[p] f) := by
  have hc : Continuous (translate hq) := continuous_aeval _
  exact congrFun ((denseRange_toPowerSeries ℤ_[p]).equalizer
    ((derivative_continuous p).comp hc) (hc.comp (derivative_continuous p))
    (funext (translate_deriv_poly hq))) f

theorem derivative_map {A B : Type} [CommRing A] [CommRing B] (i : A →+* B)
    (f : PowerSeries A) :
    derivative B (PowerSeries.map i f) = PowerSeries.map i (derivative A f) := by
  ext n
  rw [coeff_derivative,coeff_map,coeff_map,coeff_derivative,map_mul,map_add,map_natCast,map_one]

theorem local_deriv (K : Type) [Field K] [Algebra ℚ_[p] K] (hq : ‖q‖ < 1) (f : S) :
    derivative K (localPS K hq f) = localPS K hq (derivative ℤ f) := by
  unfold localPS shifted
  simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom]
  rw [derivative_map,translate_deriv,derivative_map]

theorem deriv_ls (K : Type) [Field K] (f : LaurentSeries K) (n : ℤ) :
    (LaurentSeries.derivative K f).coeff n = ((n:K)+1) * f.coeff (n+1) := by
  simpa [zsmul_eq_mul] using LaurentSeries.derivative_iterate_coeff (R := K) 1 f n

theorem deriv_of_PS (K : Type) [Field K] (f : PowerSeries K) :
    LaurentSeries.derivative K (HahnSeries.ofPowerSeries ℤ K f) =
      HahnSeries.ofPowerSeries ℤ K (derivative K f) := by
  ext n
  rw [deriv_ls]
  rcases le_or_gt 0 n with hn|hn
  · lift n to ℕ using hn
    rw [← Int.natCast_succ,HahnSeries.ofPowerSeries_apply_coeff,
      HahnSeries.ofPowerSeries_apply_coeff,coeff_derivative,Int.cast_natCast,mul_comm]
  · rw [ofPowerSeries_coeff_of_neg _ hn]
    by_cases h : n = -1
    · simp [h]
    · rw [ofPowerSeries_coeff_of_neg _ (show n+1 < 0 by omega),mul_zero]

theorem localLS_deriv (K : Type) [Field K] [Algebra ℚ_[p] K] (hq : ‖q‖ < 1) (f : S) :
    LaurentSeries.derivative K (localLS K hq f) = localLS K hq (derivative ℤ f) := by
  rw [localLS,RingHom.comp_apply,RingHom.comp_apply,deriv_of_PS,local_deriv]

end CuspDisk.Infinity
