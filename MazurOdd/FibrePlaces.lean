import MazurOdd.SpDetect
/-! Valuations above a geometric place, with explicit agreement of
residue maps even though the ambient residue field is not identified
with the field of constants. -/
noncomputable section
namespace CuspDisk.Generic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open ModularCurve AlgebraicCurve StablePlace CuspDisk.Infinity CuspDisk.Shrink
open CuspDisk.Points CuspDisk.Neron PowerSeries TrivSqZeroExt
open scoped KaehlerDifferential Classical
variable {N p : ℕ} [Fact N.Prime] [Fact p.Prime] {K : Type} [Field K]
variable {J : JZeroNeronIdentityComponent N}

open Filter
namespace Fibre

variable {n : ℕ} [NeZero n] {v : Pt N}
theorem degree_one (w : Pt n) : w.deg = 1 := by
  let : IsCurveOver L (M n) := isCurveOver_modularFunctionFieldBar n
  exact IsCurveOver.deg_eq_one_of_isAlgClosed w

def Above (v : Pt N) (i : M n →ₐ[L] Closure N) (w : Pt n) :=
  w.toValuationSubring = (V v).comap i.toRingHom

variable {i : M n →ₐ[L] Closure N} {w : Pt n}

theorem Above.base (v : Pt N) : Above v (inclusion N) v := (V_spec _).symm

theorem Above.restrict (h : Above v i w) {m : ℕ} [NeZero m]
    (a : M m →ₐ[L] M n) (ha : a.toRingHom.IsIntegral) :
    Above v (i.comp a) (w.restrictAlong a ha) := by
  unfold Above at *
  change w.toValuationSubring.comap a.toRingHom = _
  rw [h]
  rfl

theorem Above.unique {w' : Pt n} (h : Above v i w) (h' : Above v i w') : w = w' :=
  Place.ext (h.trans h'.symm)

theorem above_exists (v : Pt N) (b : M N →ₐ[L] M n)
    (i : M n →ₐ[L] Closure N) (hi : i.comp b = inclusion N) :
    ∃ w, Above v i w := by
  let : FiniteDimensional ↥(IntermediateField.adjoin L ({jBar n} : Set (M n))) (M n) :=
    finiteDimensional_adjoin_coeffEmb_jq_full L n
  apply Place.exists_toValuationSubring_eq_comap_ringHom (jBar n) i.toRingHom (V v)
  · intro x
    change i (algebraMap L (M n) x) ∈ _
    rw [i.commutes]
    exact (liftL v x).2
  · by_contra! h
    apply v.ne_top'
    apply top_unique
    intro x _
    rw [← V_spec v,ValuationSubring.mem_comap]
    change inclusion N x ∈ _
    rw [← hi]
    exact h (b x)

theorem Above.mem (h : Above v i w) (x : M n) :
    i x ∈ V v ↔ x ∈ w.toValuationSubring := by rw [show w.toValuationSubring = _ from h]; rfl

def Above.lift (h : Above v i w) : ↥w.toValuationSubring →+* V v :=
  (i.toRingHom.comp w.toValuationSubring.subtype).codRestrict (V v) fun x =>
    (h.mem x).mpr x.2

theorem Above.local_lift (h : Above v i w) : IsLocalHom h.lift := by
  constructor
  intro x hx
  obtain ⟨a,ha⟩ := hx.exists_right_inv
  have he : i (x : M n) * (a : Closure N) = 1 := congrArg (V v).subtype ha
  have hh : i (x : M n)⁻¹ = (a : Closure N) := by
    rw [map_inv₀]
    exact inv_eq_of_mul_eq_one_right he
  have hm := (h.mem (x : M n)⁻¹).mp (by rw [hh]; exact a.2)
  have hn : (x : M n) ≠ 0 := by
    intro hz
    rw [hz,map_zero,zero_mul] at he
    exact zero_ne_one he
  exact IsUnit.of_mul_eq_one (⟨(x : M n)⁻¹,hm⟩ : w.toValuationSubring)
    (Subtype.ext (mul_inv_cancel₀ hn))

theorem Above.res (h : Above v i w) (x : w.toValuationSubring) :
    red v (h.lift x) = toκ v (w.evalAt x) := by
  let c := w.evalAt x
  let a := (⟨algebraMap L (M n) c,w.algebraMap_mem' c⟩ : w.toValuationSubring)
  have ha : h.lift a = liftL v c := Subtype.ext (i.commutes c)
  have he : IsLocalRing.residue _ (x-a) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact (w.algebraMap_evalAt (w.isRational_iff_deg_eq_one.mpr (degree_one w)) x.2).symm
  have hl := h.local_lift
  have ht : red v (h.lift (x-a)) = 0 := by
    rw [red,IsLocalRing.residue_eq_zero_iff]
    exact fun hu => ((IsLocalRing.residue_eq_zero_iff _).mp he) (hl.map_nonunit _ hu)
  rw [map_sub,ha,map_sub,sub_eq_zero] at ht
  exact ht

end Fibre
end CuspDisk.Generic
