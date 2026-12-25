import MazurOdd.ActualHecke
/-! Specialization of a single group-valued point from Laurent-series
equality, via the entire local valuation ring of the specified place. -/
noncomputable section
namespace CuspDisk.Generic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open ModularCurve AlgebraicCurve StablePlace CuspDisk.Infinity CuspDisk.Shrink
open CuspDisk.Points CuspDisk.Neron PowerSeries TrivSqZeroExt
open scoped KaehlerDifferential Classical
variable {N p : ℕ} [Fact N.Prime] [Fact p.Prime] {K : Type} [Field K]
variable {J : JZeroNeronIdentityComponent N}

open Filter MazurDescent
namespace Fibre
open scoped TensorProduct
variable {q : ℤ_[p]}


theorem power_lift (x : LaurentSeries K) (hx : 0 ≤ x.order) :
    ∃ g : PowerSeries K, ls K g = x := by
  refine ⟨PowerSeries.mk (fun n => x.coeff n),?_⟩
  ext n
  by_cases hn : n < 0
  · rw [ls,ofPowerSeries_coeff_of_neg _ hn,HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hn hx)]
  obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hn)
  rw [ls,HahnSeries.ofPowerSeries_apply_coeff,PowerSeries.coeff_mk]

theorem reduce_at (x : Pts J.comm (PS p)) (y : Y J) (hy : Pin y) (w : Pt N)
    (u : PS p →+* PowerSeries K) (i : M N →+* LaurentSeries K) (k : L →+* K)
    (h : move ((ls K).comp u) x = move i y)
    (hv : ∀ f : M N, f ∈ w.toValuationSubring → 0 ≤ (i f).order)
    (he : ∀ f : M N, f ∈ w.toValuationSubring → k (w.evalAt f) = (i f).coeff 0) :
    move (PowerSeries.constantCoeff.comp u) x = move k (rational J (aj w)) := by
  obtain ⟨g,hg⟩ := lift_through (ls K) (HahnSeries.ofPowerSeries_injective (Γ := ℤ))
    (i.comp w.toValuationSubring.subtype) (fun f => power_lift _ (hv f f.2))
  have hg' : (ls K).comp g = i.comp w.toValuationSubring.subtype := RingHom.ext hg
  have hc : PowerSeries.constantCoeff.comp g = k.comp (residue w (degree_one w)) := by
    ext1 f
    rw [RingHom.comp_apply,RingHom.comp_apply,residue_eq,he _ f.2]
    have ht := hg f
    change ls K (g f) = i (f : M N) at ht
    rw [← ht]
    exact ((HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (g f) 0).trans
      (by rw [coeff_zero_eq_constantCoeff])).symm
  obtain ⟨a,ha,hr⟩ := hy w
  have h' : move u x = move g a := by
    apply point_inj J (ls K) (HahnSeries.ofPowerSeries_injective (Γ := ℤ))
    rw [← move_comp,← move_comp,h,hg',move_comp,ha]
  rw [move_comp,h',← move_comp,hc,move_comp,hr]

open scoped PowerSeries.WithPiTopology
local instance : IsLinearTopology ℤ_[p] ℤ_[p] := linear_padic

theorem translate_const (hq : ‖q‖ < 1) :
    PowerSeries.constantCoeff.comp (translate hq).toRingHom = (atQ hq).toRingHom := by
  have hh (g : PS p) :
      PowerSeries.constantCoeff (translate hq g) = atQ hq g := by
    let a : PS p →ₐ[ℤ_[p]] ℤ_[p] :=
      { PowerSeries.constantCoeff with commutes' := fun c => PowerSeries.constantCoeff_C c }
    have hc : Continuous (a.comp (translate hq)) :=
      (PowerSeries.WithPiTopology.continuous_constantCoeff ℤ_[p]).comp (continuous_aeval (can_translate hq))
    have hu := aeval_unique hc
    have hg : (a.comp (translate hq)) X = q := by
      change constantCoeff (translate hq X) = _
      rw [translate_X,map_add,constantCoeff_C,constantCoeff_X,add_zero]
    have hu' : a.comp (translate hq) = atQ hq := by
      rw [← hu]
      unfold atQ
      congr 1
    exact DFunLike.congr_fun hu' g
  exact RingHom.ext hh

end Fibre
end CuspDisk.Generic
