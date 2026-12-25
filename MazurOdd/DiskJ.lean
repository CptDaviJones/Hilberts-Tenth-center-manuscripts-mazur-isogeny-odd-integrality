import MazurOdd.DiskEval
import MazurOdd.JIntegral

namespace CuspDisk
noncomputable section
open PowerSeries ModularCurve
variable {p N : ℕ} [hp : Fact p.Prime]

def qj {x : ℤ_[p]} (hx : ‖x‖ < 1) : ℚ_[p] :=
  (ev hx jNum : ℚ_[p]) / (x : ℚ_[p])

theorem norm_qj {x : ℤ_[p]} (hx : ‖x‖ < 1) : ‖qj hx‖ = ‖x‖⁻¹ := by
  have hU : IsUnit jNum := isUnit_iff_constantCoeff.mpr (by simp)
  unfold qj
  rw [norm_div,PadicInt.padic_norm_e_of_padicInt,PadicInt.padic_norm_e_of_padicInt,PadicInt.isUnit_iff.mp
      (hU.map (ev hx)),one_div]

theorem qj_inv (a : ℚ_[p]) (ha : 1 < ‖a‖) :
    ∃ (x : ℤ_[p]) (hx : ‖x‖ < 1), x ≠ 0 ∧ qj hx = a := by
  have h : ‖a⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ ha
  let y : ℤ_[p] := ⟨a⁻¹, h.le⟩
  have hy : ‖y‖ < 1 := h
  obtain ⟨x,hx,e,hxy⟩ := invert hy jNum constantCoeff_jNum
  have ha0 : a ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans ha)
  have hy0 : y ≠ 0 := PadicInt.coe_ne_zero.mp (inv_ne_zero ha0)
  have hx0 : x ≠ 0 := norm_pos_iff.mp (hxy.symm ▸ norm_pos_iff.mpr hy0)
  refine ⟨x,hx,hx0, (div_eq_iff (PadicInt.coe_ne_zero.mpr hx0)).mpr ?_⟩
  have ex : (x : ℚ_[p]) = a⁻¹ * (ev hx jNum : ℚ_[p]) := by
    exact (congrArg (algebraMap ℤ_[p] ℚ_[p]) e).trans (map_mul _ _ _)
  rw [ex,mul_inv_cancel_left₀ ha0]

theorem expandPS (N : ℕ) [NeZero N] (f : PowerSeries ℤ) :
    qExpand ℤ N (HahnSeries.ofPowerSeries ℤ ℤ f) =
    HahnSeries.ofPowerSeries ℤ ℤ (expand N (NeZero.ne N) f) := by
  ext k
  by_cases hk : (N : ℤ) ∣ k
  · obtain ⟨m,rfl⟩ := hk
    rw [qExpand_coeff_mul]
    rcases le_or_gt 0 m with hm|hm
    · lift m to ℕ using hm
      rw [← Nat.cast_mul, HahnSeries.ofPowerSeries_apply_coeff,
        HahnSeries.ofPowerSeries_apply_coeff, coeff_expand_mul]
    · rw [ofPowerSeries_coeff_of_neg _ hm, ofPowerSeries_coeff_of_neg _ (mul_neg_of_pos_of_neg
        (by exact_mod_cast NeZero.pos N) hm)]
  · rw [qExpand_coeff_of_not_dvd _ _ hk]
    rcases le_or_gt 0 k with hk'|hk'
    · lift k to ℕ using hk'
      rw [HahnSeries.ofPowerSeries_apply_coeff, coeff_expand_of_not_dvd]
      exact fun he => hk (by exact_mod_cast he)
    · rw [ofPowerSeries_coeff_of_neg _ hk']

theorem extend_eval {x : ℤ_[p]} (hx : ‖x‖ < 1) (hx0 : x ≠ 0) :
    ∃ e : LaurentSeries ℤ →+* ℚ_[p], ∀ f : PowerSeries ℤ,
      e (HahnSeries.ofPowerSeries ℤ ℤ f) = (ev hx f : ℚ_[p]) := by
  let g := (algebraMap ℤ_[p] ℚ_[p]).comp (ev hx)
  have hg : ∀ t : Submonoid.powers (X : PowerSeries ℤ), IsUnit (g t.val) := by
    rintro ⟨t,n,rfl⟩
    change IsUnit (g (X ^ n))
    rw [map_pow]
    apply IsUnit.pow
    simp [g,PadicInt.algebraMap_apply,hx0]
  exact ⟨IsLocalization.lift hg, IsLocalization.lift_eq hg⟩

theorem qj_root [NeZero N] (d : ModularPolynomialData N)
    {x : ℤ_[p]} (hx : ‖x‖ < 1) (hx0 : x ≠ 0) (hy : ‖x ^ N‖ < 1) :
    d.Φ.eval₂ (Polynomial.aeval (R := ℤ) (qj hx)).toRingHom (qj hy) = 0 := by
  obtain ⟨e,he⟩ := extend_eval hx hx0
  have hX : e (HahnSeries.single (1:ℤ) 1) = (x : ℚ_[p]) := by
    simpa [HahnSeries.ofPowerSeries_X] using he X
  have hi : e (HahnSeries.single (-1:ℤ) 1) = (x : ℚ_[p])⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← hX, ← map_mul,HahnSeries.single_mul_single]
    simp
  have hj : e jqInt = qj hx := by
    rw [jqInt,map_mul,hi,he,qj,div_eq_mul_inv,mul_comm]
  have hn : e (jqIntN N) = qj hy := by
    have hsn : HahnSeries.single ((N:ℤ) * (-1:ℤ)) (1:ℤ) =
        (HahnSeries.single (-1:ℤ) (1:ℤ)) ^ N := by
      rw [HahnSeries.single_pow,one_pow,nsmul_eq_mul]
    rw [jqIntN,jqInt,map_mul,qExpand_single,hsn,map_mul,map_pow,hi,
      expandPS,he,ev_expanded hx N (NeZero.ne N) hy,qj,PadicInt.coe_pow,
      div_eq_mul_inv,inv_pow,mul_comm]
  have ecomp : e.comp evalAtJInt = (Polynomial.aeval (R := ℤ) (qj hx)).toRingHom := by
    refine Polynomial.ringHom_ext' (Subsingleton.elim _ _) ?_
    simp [hj]
  have hz := congrArg e d.eval_int_eq_zero
  rwa [map_zero,Polynomial.hom_eval₂,ecomp,hn] at hz
end
end CuspDisk
