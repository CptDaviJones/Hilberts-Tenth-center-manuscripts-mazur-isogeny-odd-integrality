import MazurOdd.GenericJet
import MazurOdd.PointChart
/-! An integral arc through the origin is constant as soon as all
positive coefficients of its logarithmic velocity in one chart vanish. -/
noncomputable section
namespace CuspDisk.Points
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open GoodReductionJacobian.RelativeGroupLaw
variable {G : Scheme.{0}} {g : G ⟶ Spec (CommRingCat.of ℤ)}
  {L : RelativeGroupLaw ℤ g} {hc : L.IsCommutative}
open CuspDisk.Shrink PowerSeries TrivSqZeroExt
variable {p : ℕ} [Fact p.Prime]

theorem no_speed (f : PS p) (h : euler f = 0) : f = PowerSeries.C (constantCoeff f) := by
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ n =>
    have hh := coeff_euler f (n+1)
    rw [h,map_zero] at hh
    simpa using (mul_eq_zero.mp hh.symm).resolve_right (by exact_mod_cast Nat.succ_ne_zero n)

theorem velocity_detects (C : Chart hc p) (x : Pts hc (PS p))
    (h0 : move (PowerSeries.constantCoeff (R := ℤ_[p])) x = 0)
    (hx : velocity x = 0) : x = 0 := by
  obtain ⟨f,hf⟩ := lift_of_map C.j (PowerSeries.constantCoeff (R := ℤ_[p]))
    x C.e (h0.trans C.unit.symm)
  rw [← hf,velocity,AddMonoidHom.sub_apply,sub_eq_zero,move_pt,move_pt] at hx
  have hh := inj C.j hx
  have he : f = PowerSeries.C.comp (PowerSeries.constantCoeff.comp f) := by
    ext1 r
    exact no_speed (f r) (congrArg TrivSqZeroExt.snd (DFunLike.congr_fun hh r))
  rw [← hf] at h0 ⊢
  exact (congrArg (pt C.j hc) he).trans (by rw [← move_pt,← move_pt,h0,map_zero])

theorem velocity_const (C : Chart hc p) (x : Pts hc (PS p)) (r : C.R) :
    PowerSeries.constantCoeff (C.coordinates x r).snd = 0 := by
  let d := PowerSeries.constantCoeff (R := ℤ_[p])
  let a := Generic.twist d 1
  have ha : a.comp jet = a.comp (inc (PS p)) := by
    ext1 f
    refine TrivSqZeroExt.ext rfl ?_
    change PowerSeries.constantCoeff (euler f) * 1 = 0 * (1 : ℤ_[p])
    rw [← coeff_zero_eq_constantCoeff,coeff_euler,Nat.cast_zero,mul_zero]
  have hb : a.comp (C.coordinates x) = (inc ℤ_[p]).comp C.e := by
    apply inj C.j (hc := hc)
    rw [← move_pt,← move_pt,C.coordinates_eq,C.unit,map_zero,velocity,
      AddMonoidHom.sub_apply,map_sub,← move_comp,← move_comp,ha,sub_self]
  have hz := congrArg TrivSqZeroExt.snd (DFunLike.congr_fun hb r)
  change PowerSeries.constantCoeff (C.coordinates x r).snd * 1 = 0 at hz
  simpa only [_root_.mul_one] using hz

theorem velocity_nonzero (C : Chart hc p) (x : Pts hc (PS p))
    (h0 : move (PowerSeries.constantCoeff (R := ℤ_[p])) x = 0)
    (hx : x ≠ 0) :
    ∃ (r : C.R) (n : ℕ), 0 < n ∧ coeff n (C.coordinates x r).snd ≠ 0 := by
  by_contra! h
  apply hx
  apply velocity_detects C x h0
  rw [← C.coordinates_eq]
  have he : C.coordinates x = (inc (PS p)).comp ((baseDual (PS p)).comp (C.coordinates x)) := by
    ext1 r
    refine TrivSqZeroExt.ext rfl ?_
    change (C.coordinates x r).snd = 0
    ext n
    rw [map_zero]
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · rw [coeff_zero_eq_constantCoeff,velocity_const]
    · exact h r n hn
  exact (congrArg (pt C.j hc) he).trans (by
    rw [← move_pt,← move_pt,C.coordinates_eq,velocity_fst (hc := hc) (p := p) x,map_zero])

end CuspDisk.Points
