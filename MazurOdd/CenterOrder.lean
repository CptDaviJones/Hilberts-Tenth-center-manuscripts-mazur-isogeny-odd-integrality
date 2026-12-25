import MazurOdd.DiskPoint
import Theorems.Thm_ModularCurve_coeffEmb_jqN
import Theorems.Thm_AlgebraicCurve_Place_isRational_iff_deg_eq_one
/-! Detect a place from the first two coefficients after changing centre. -/
noncomputable section
namespace CuspDisk.Infinity
open PowerSeries ModularCurve AlgebraicCurve StablePlace
variable {K : Type} [Field K] {N : ℕ} [NeZero N]
abbrev ls (K : Type) [Field K] := HahnSeries.ofPowerSeries ℤ K

theorem ord_nonneg (f : PowerSeries K) : 0 ≤ (ls K f).order := by
  by_contra! h
  have he := HahnSeries.coeff_order_eq_zero.mp (ofPowerSeries_coeff_of_neg f h)
  rw [he] at h
  simp at h

theorem ord_pos {f : PowerSeries K} (hf : ls K f ≠ 0) (h0 : constantCoeff f = 0) :
    0 < (ls K f).order := by
  refine lt_of_le_of_ne (ord_nonneg f) ?_
  intro he
  apply hf
  apply HahnSeries.coeff_order_eq_zero.mp
  rw [← he]
  exact (HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) f 0).trans
    (by rwa [coeff_zero_eq_constantCoeff])

theorem ord_one {f : PowerSeries K} (h0 : constantCoeff f = 0) (h1 : coeff 1 f ≠ 0) :
    (ls K f).order = 1 := by
  have h : (ls K f).coeff 1 ≠ 0 := by
    simpa only [ls,Nat.cast_one] using (show (ls K f).coeff ((1 : ℕ) : ℤ) ≠ 0 by
      rwa [ls,HahnSeries.ofPowerSeries_apply_coeff])
  have h' : ls K f ≠ 0 := fun he => h (by rw [he];rfl)
  have := ord_pos h' h0
  have := HahnSeries.order_le_of_coeff_ne_zero h
  omega

theorem ord_from_quotient {f g : PowerSeries K} {y : LaurentSeries K} {c : K}
    (hy : y ≠ HahnSeries.C c) (h : y * ls K g = ls K f)
    (hg : constantCoeff g ≠ 0) (he : constantCoeff f = c * constantCoeff g) :
    0 < (y - HahnSeries.C c).order := by
  obtain ⟨u,hu⟩ := (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hg)).exists_right_inv
  have hh : y = ls K (f*u) := by
    rw [map_mul,← h,mul_assoc,← map_mul,hu,map_one,mul_one]
  rw [hh] at hy ⊢
  rw [← HahnSeries.ofPowerSeries_C,← map_sub]
  apply ord_pos
  · rw [map_sub,HahnSeries.ofPowerSeries_C]
    exact sub_ne_zero.mpr hy
  · rw [map_sub,map_mul,constantCoeff_C,he,mul_assoc,← map_mul,hu,map_one,mul_one,sub_self]

theorem j_ne_const (N : ℕ) [NeZero N] (a : L) : jBar N ≠ algebraMap L (M N) a := by
  intro he
  have h : coeffEmb L jq = algebraMap L (LaurentSeries L) a :=
    congrArg (fun x : M N => (x : LaurentSeries L)) he
  rw [← jqN_one,coeffEmb_jqN,jqNModC,qExpand_one_apply] at h
  exact transcendental_jqModC L (h ▸ isAlgebraic_algebraMap a)

theorem jp_ne_const (N : ℕ) [NeZero N] (a : L) : jpBar N ≠ algebraMap L (M N) a := by
  intro he
  have h : coeffEmb L (jqN N) = algebraMap L (LaurentSeries L) a :=
    congrArg (fun x : M N => (x : LaurentSeries L)) he
  rw [coeffEmb_jqN,algebraMap_laurentSeries_eq_single] at h
  have hh : qExpand L N (jqModC L) = qExpand L N (HahnSeries.single 0 a) := by
    rw [qExpand_single,mul_zero]
    exact h
  have hh' := qExpand_injective (R := L) N hh
  apply transcendental_jqModC L
  rw [hh',← algebraMap_laurentSeries_eq_single]
  exact isAlgebraic_algebraMap a

end CuspDisk.Infinity
