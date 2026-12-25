import MazurOdd.TwoCusps
import Theorems.Thm_ModularCurve_ord_cuspZeroBar_coeffEmb_jq
import Theorems.Thm_ModularCurve_deg_cuspZeroBar
import Theorems.Thm_ModularCurve_isFrickeAutFull_frickeInvolutionFull_prime
noncomputable section
namespace CuspDisk.Generic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open ModularCurve AlgebraicCurve StablePlace CuspDisk.Infinity CuspDisk.Shrink
open CuspDisk.Points CuspDisk.Neron PowerSeries TrivSqZeroExt
open scoped KaehlerDifferential Classical
variable {N p : ℕ} [Fact N.Prime] [Fact p.Prime] {K : Type} [Field K]
variable [Algebra ℚ_[p] K] [Algebra L K]
variable {J : JZeroNeronIdentityComponent N}

open AlgebraicCurve.TwoChartIntegralModel

def residue (v : Pt N) (hv : v.deg = 1) : ↥v.toValuationSubring →+* L :=
  (RingEquiv.ofBijective (algebraMap L v.ResidueField)
    ⟨(algebraMap L v.ResidueField).injective,v.isRational_iff_deg_eq_one.mpr hv⟩).symm.toRingHom.comp
    (IsLocalRing.residue _)

omit [Fact N.Prime] in
theorem residue_eq (v : Pt N) (hv : v.deg = 1) (r : v.toValuationSubring) :
    residue v hv r = v.evalAt r := by
  apply (algebraMap L v.ResidueField).injective
  rw [v.algebraMap_evalAt (v.isRational_iff_deg_eq_one.mpr hv) r.2]
  exact RingEquiv.apply_symm_apply
    (RingEquiv.ofBijective (algebraMap L v.ResidueField)
      ⟨(algebraMap L v.ResidueField).injective,v.isRational_iff_deg_eq_one.mpr hv⟩) _

abbrev other (N : ℕ) [Fact N.Prime] := (cuspZeroBar N).toValuationSubring

def embedF (N : ℕ) [Fact N.Prime] : F N →+* M N :=
  (baseChangeEquiv L (modularFunctionFieldFull N)).toRingEquiv.toRingHom.comp
    Algebra.TensorProduct.includeRight.toRingHom

theorem j_other (N : ℕ) [Fact N.Prime] :
    embedF N (IgusaScheme.jFull N)⁻¹ ∈ other N := by
  have he : embedF N (IgusaScheme.jFull N) = jBar N := by
    change (baseChangeEquiv L (modularFunctionFieldFull N))
      (TensorProduct.tmul ℚ (1 : L) (IgusaScheme.jFull N)) = _
    rw [baseChangeEquiv_tmul,map_one,one_mul]
    rfl
  rw [map_inv₀,he]
  by_cases hz : (jBar N)⁻¹ = 0
  · rw [hz]; exact zero_mem _
  apply ((cuspZeroBar N).mem_iff_ord_nonneg hz).mpr
  rw [Place.ord_inv]
  have h : (cuspZeroBar N).ord (jBar N) = -(N : ℤ) :=
    ord_cuspZeroBar_coeffEmb_jq N (isFrickeAutFull_frickeInvolutionFull_prime N)
  rw [h,neg_neg]
  positivity

theorem regular_other (r : InfRing N) : generic N r ∈ other N := by
  let j := IgusaScheme.jFull N
  let A := Algebra.adjoin ℤ ({j⁻¹} : Set (F N))
  let V := other N
  have mem (x : F N) (hx : x ∈ A) : embedF N x ∈ V := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      have he : x = j⁻¹ := hx
      rw [he]
      exact j_other N
    | algebraMap a =>
      rw [algebraMap_int_eq,Int.coe_castRingHom,map_intCast]
      exact intCast_mem _ a
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  let φ : A →+* V := (embedF N |>.comp A.val.toRingHom).codRestrict V fun x => mem x x.2
  have he : (algebraMap V (M N)).comp φ = (embedF N).comp (algebraMap A (F N)) := rfl
  have hi : IsIntegral A (r : F N) := r.property
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (hi.map_of_comp_eq φ _ he)
  change embedF N (r : F N) ∈ V
  rw [← ha]
  exact a.2

def toOther (N : ℕ) [Fact N.Prime] : InfRing N →+* other N :=
  (generic N).codRestrict (other N) regular_other

def valueZero (N : ℕ) [Fact N.Prime] : InfRing N →+* L :=
  (residue (cuspZeroBar N) (deg_cuspZeroBar N)).comp (toOther N)

theorem at_zero (N : ℕ) [Fact N.Prime] : At (cuspZeroBar N) (valueZero N) := by
  intro r
  rw [← generic_spec]
  exact ⟨regular_other r,(residue_eq _ (deg_cuspZeroBar N) (toOther N r)).symm⟩

omit [Fact N.Prime] in
theorem residue_local (v : Pt N) (hv : v.deg = 1) :
    IsLocalHom (residue v hv) := by
  unfold residue
  infer_instance

end CuspDisk.Generic
