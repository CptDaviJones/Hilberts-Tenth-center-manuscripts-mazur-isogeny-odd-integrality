import MazurOdd.DiskExtension
/-! Reduction to finitely many functions. The curve model gives every
function, its regularity at infinity, and the zero-th coefficient. -/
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


abbrev O (N : ℕ) [Fact N.Prime] := (cuspInftyBar N).toValuationSubring

theorem finite_generators (C : Chart J.comm p) :
    ∃ B : Finset C.R, Algebra.adjoin ℤ (B : Set C.R) = ⊤ := by
  let : LocallyOfFiniteType J.g := J.locallyOfFiniteType
  have hh : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℤ C.R))) := by
    rw [specZIsTerminal.hom_ext (Spec.map (CommRingCat.ofHom (algebraMap ℤ C.R))) (C.j ≫ J.g)]
    infer_instance
  have ht : RingHom.FiniteType (algebraMap ℤ C.R) := HasRingHomProperty.Spec_iff.mp hh
  have : Algebra.FiniteType ℤ C.R := by
    rw [← RingHom.finiteType_algebraMap]
    exact ht
  exact Algebra.FiniteType.out

theorem infinity_zero (N : ℕ) [Fact N.Prime] : aj (cuspInftyBar N) = 0 := by
  rw [← project_single]
  change Pic0.mk _ = _
  rw [← Pic0.mk_zero]
  apply congrArg Pic0.mk
  apply Subtype.ext
  change Finsupp.single (cuspInftyBar N) (1 : ℤ) - Divisor.degree (Finsupp.single (cuspInftyBar N) 1) •
    Finsupp.single (cuspInftyBar N) 1 = 0
  simp [Divisor.degree_single,deg_cuspInftyBar]

theorem chart_values (y : Y J) (hy : Pin y) (C : Chart J.comm p) :
    ∃ f : C.R →+* ↥(O N), pt C.j J.comm ((O N).subtype.comp f) = y ∧
      pt C.j J.comm ((residue (cuspInftyBar N) (degree_one _)).comp f) = 0 := by
  let k := residue (cuspInftyBar N) (degree_one _)
  let : IsLocalHom k := residue_local _ _
  obtain ⟨e,he⟩ := FieldForm.unitK (K := L) C
  obtain ⟨u,hu,h⟩ := hy (cuspInftyBar N)
  rw [infinity_zero,map_zero] at h
  obtain ⟨f,hf⟩ := lift_of_map C.j k u e (h.trans he.symm)
  exact ⟨f,by rw [← move_pt,hf,hu],by rw [← move_pt,hf,h]⟩

def fldZero (f : O N) := residue (cuspInftyBar N) (degree_one _) f

theorem coeff_at_zero (f : O N) :
    fldZero (N := N) f = (fieldIncl N f).coeff 0 := by
  rw [fldZero,residue_eq,cusp_eval _ f.2]

theorem extend_finite (C : Chart J.comm p) (f : C.R →+* ↥(O N))
    (B : Finset C.R) (hB : Algebra.adjoin ℤ (B : Set C.R) = ⊤)
    (g : M N →+* World p) (hg : Compatible g)
    (h : ∀ r ∈ B, ∃ a : PS p, incP p a = g (f r)) :
    Extends p (pt C.j J.comm ((O N).subtype.comp f)) := by
  have he (r : C.R) : ∃ a : PS p, incP p a = g (f r) := by
    have hr : r ∈ Algebra.adjoin ℤ (B : Set C.R) := by rw [hB]; trivial
    induction hr using Algebra.adjoin_induction with
    | mem r hr => exact h r hr
    | algebraMap a =>
      refine ⟨(a : PS p),?_⟩
      change incP p _ = (g.comp ((O N).subtype.comp f)) (algebraMap ℤ C.R a)
      rw [algebraMap_int_eq,Int.coe_castRingHom,map_intCast,map_intCast]
    | add x y _ _ hx hy =>
      obtain ⟨a,ha⟩ := hx
      obtain ⟨b,hb⟩ := hy
      exact ⟨a+b,by rw [map_add,ha,hb,map_add]; exact (map_add g _ _).symm⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a,ha⟩ := hx
      obtain ⟨b,hb⟩ := hy
      exact ⟨a*b,by rw [map_mul,ha,hb,map_mul]; exact (map_mul g _ _).symm⟩
  obtain ⟨a,ha⟩ := lift_through (incP p) (incP_inj p)
    (g.comp ((O N).subtype.comp f)) he
  refine ⟨pt C.j J.comm a,g,hg,?_⟩
  rw [move_pt,move_pt]
  exact congrArg (pt C.j J.comm) (RingHom.ext ha)

end Fibre
end CuspDisk.Generic
