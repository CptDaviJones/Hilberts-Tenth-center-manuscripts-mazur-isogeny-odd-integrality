import MazurOdd.CenterHom
import MazurOdd.CenterOrder

/-! Identification of the translated expansion with the specified FLT place,
including all integral chart functions, not only the two j coordinates. -/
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
variable [CharZero K] {P : Pole N p}

theorem rational_const (a : ℚ) :
    algebraMap ℚ_[p] K (a : ℚ_[p]) = algebraMap L K (algebraMap ℚ L a) := by
  have h : algebraMap ℚ L a = (a : L) := by simpa using map_ratCast (algebraMap ℚ L) a
  rw [map_ratCast,h,map_ratCast]

theorem center_unif (N : ℕ) [NeZero N] (z : ℤ_[p]) (hz : ‖z‖ < 1)
    (c : L) (he : scalar p K (ev hz reciprocal) = algebraMap L K c) :
    (center K N hz ((jBar N)⁻¹ - algebraMap L (M N) c)).order = 1 := by
  rw [map_sub,center_reciprocal,center_const,← HahnSeries.ofPowerSeries_C,localLS,
    RingHom.comp_apply,← map_sub]
  apply ord_one
  · rw [map_sub,local_constant,he,constantCoeff_C,sub_self]
  · rw [map_sub,coeff_C,if_neg (by decide : (1:ℕ) ≠ 0),sub_zero,localPS,
      RingHom.comp_apply,coeff_map]
    exact fun h => shifted_reciprocal hz (scalar_inj p K (h.trans (map_zero _).symm))

theorem reciprocal_value (z : Parameter P) :
    scalar p K (ev z.small reciprocal) = algebraMap L K (P.a⁻¹) := by
  have hh : (ev z.small reciprocal : ℚ_[p]) = (z.a : ℚ_[p])⁻¹ := by
    rw [← z.j]
    apply eq_inv_of_mul_eq_one_left
    have h := congrArg (ev z.small) reciprocal_mul
    rw [map_mul,ev_X] at h
    rw [qj,← mul_div_assoc,← PadicInt.coe_mul,h,div_self (PadicInt.coe_ne_zero.mpr z.nz)]
  change algebraMap ℚ_[p] K (ev z.small reciprocal : ℚ_[p]) = _
  rw [hh,map_inv₀,rational_const,z.first,map_inv₀]

theorem center_j (z : Parameter P) :
    0 < (center K N z.small (jBar N - algebraMap L (M N) P.a)).order := by
  have hn : center K N z.small (jBar N) ≠ HahnSeries.C (algebraMap L K P.a) := by
    rw [← center_const N z.small]
    exact fun h => j_ne_const N _ ((center K N z.small).injective h)
  rw [map_sub,center_const]
  have h := center_rel (K := K) z.small (IgusaScheme.jFull N) jNum X jq_mul_X
  refine ord_from_quotient hn h ?_ ?_
  · rw [local_constant,ev_X]
    exact fun h => z.nz (scalar_inj p K (h.trans (map_zero _).symm))
  · rw [local_constant,local_constant,ev_X]
    change algebraMap ℚ_[p] K (ev z.small jNum : ℚ_[p]) =
      _ * algebraMap ℚ_[p] K (z.x : ℚ_[p])
    have hj := (div_eq_iff (PadicInt.coe_ne_zero.mpr z.nz)).mp z.j
    rw [hj,map_mul,rational_const,z.first]

theorem center_jp (z : Parameter P) :
    0 < (center K N z.small (jpBar N - algebraMap L (M N) P.b)).order := by
  have hn : center K N z.small (jpBar N) ≠ HahnSeries.C (algebraMap L K P.b) := by
    rw [← center_const N z.small]
    exact fun h => jp_ne_const N _ ((center K N z.small).injective h)
  rw [map_sub,center_const]
  let f : F N := ⟨qExpand ℚ N jq, jqd_mem_full N dvd_rfl⟩
  have h := center_rel (K := K) z.small f (expand N (NeZero.ne N) jNum) (X^N) (divisor_eq N)
  refine ord_from_quotient hn h ?_ ?_
  · rw [local_constant,map_pow,ev_X]
    exact fun h => pow_ne_zero N z.nz (scalar_inj p K (h.trans (map_zero _).symm))
  · rw [local_constant,local_constant,map_pow,ev_X,ev_expanded z.small N (NeZero.ne N) z.smallN]
    change algebraMap ℚ_[p] K (ev z.smallN jNum : ℚ_[p]) =
      _ * algebraMap ℚ_[p] K ((z.x ^ N : ℤ_[p]) : ℚ_[p])
    have hj := (div_eq_iff (PadicInt.coe_ne_zero.mpr (pow_ne_zero N z.nz))).mp z.jp
    rw [hj,map_mul,rational_const,z.second]

theorem centered_at_point (z : Parameter P) :
    (∀ f : M N, f ∈ P.x.toValuationSubring ↔ 0 ≤ (center K N z.small f).order) ∧
    (∀ f : M N, P.x.ord f = (center K N z.small f).order) ∧
    ∀ f : M N, f ∈ P.x.toValuationSubring →
      algebraMap L K (P.x.evalAt f) = (center K N z.small f).coeff 0 := by
  obtain ⟨v,hv,ho,ι,hi⟩ := exists_place_of_ringHom_laurentSeries (k := L) (center K N z.small)
    (center_const _ _) ⟨_,center_unif N _ z.small _ (reciprocal_value z)⟩
  have h : v = P.x := z.unique v ⟨by rw [ho]; exact center_j z,by rw [ho];exact center_jp z⟩
  subst v
  refine ⟨hv,ho,?_⟩
  intro f hf
  have hr := P.x.isRational_iff_deg_eq_one.mpr P.deg
  rw [← ι.commutes,P.x.algebraMap_evalAt hr hf]
  exact hi ⟨f,hf⟩

theorem chart_at_point (z : Parameter P) (f : InfRing N) :
    realize (f : F N) ∈ P.x.toValuationSubring ∧
      algebraMap L K (P.x.evalAt (realize (f : F N))) = scalar p K (ev z.small (chart N f)) := by
  obtain ⟨hv,_,he⟩ := centered_at_point (K := K) z
  have hh : realize (f : F N) ∈ P.x.toValuationSubring := by
    rw [hv,center_chart]
    exact ord_nonneg _
  refine ⟨hh,?_⟩
  rw [he _ hh,center_chart,← local_constant z.small]
  exact (HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) _ 0).trans (by rw [coeff_zero_eq_constantCoeff])

end CuspDisk.Infinity
