import MazurOdd.AJModel
import Theorems.Thm_AlgebraicCurve_CurveModel_ffEquiv_symm_mem_and_evalAt_pointEquivPlace_eq_stalkClosedPointTo
/-! Map the generic point and all its local rings into the same group
scheme constructed from the relative Picard scheme. -/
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

open MazurDescent

def gen (X : CurveModel L (M N)) : Spec (CommRingCat.of (M N)) ⟶ X.C :=
  Spec.map (CommRingCat.ofHom X.ffEquiv.symm.toRingHom) ≫ X.C.fromSpecStalk (genericPoint X.C)

theorem local_curve (X : CurveModel L (M N))
    (x : {q : Spec (CommRingCat.of L) ⟶ X.C // q ≫ X.toBase = 𝟙 _}) :
    let w := X.pointEquivPlace x
    ∃ b : Spec (CommRingCat.of ↥w.toValuationSubring) ⟶ X.C,
      spec w.toValuationSubring.subtype ≫ b = gen X ∧
      spec (residue w (degree_one w)) ≫ b = x.1 := by
  let w := X.pointEquivPlace x
  let z := x.1 (IsLocalRing.closedPoint L)
  let A := X.C.presheaf.stalk z
  let f := X.ffEquiv.symm.toRingHom.comp (algebraMap A X.C.functionField)
  let h (s : A) := X.ffEquiv_symm_mem_and_evalAt_pointEquivPlace_eq_stalkClosedPointTo x s
  let g := f.codRestrict w.toValuationSubring fun s => (h s).choose
  refine ⟨Spec.map (CommRingCat.ofHom g) ≫ X.C.fromSpecStalk z,?_,?_⟩
  · have hg : w.toValuationSubring.subtype.comp g = f := rfl
    change Spec.map (CommRingCat.ofHom w.toValuationSubring.subtype) ≫
      Spec.map (CommRingCat.ofHom g) ≫ X.C.fromSpecStalk z = gen X
    rw [← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp,hg]
    let hz := genericPoint_specializes z
    have ht : CommRingCat.ofHom f = (X.C.presheaf.stalkSpecializes hz) ≫
        CommRingCat.ofHom X.ffEquiv.symm.toRingHom := rfl
    rw [ht,Spec.map_comp,Category.assoc,Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    rfl
  · have hk : CommRingCat.ofHom ((residue w (degree_one w)).comp g) =
        Scheme.stalkClosedPointTo x.1 := by
      ext s
      exact (residue_eq w (degree_one w) (g s)).trans (h s).choose_spec.2
    change Spec.map (CommRingCat.ofHom (residue w (degree_one w))) ≫
      Spec.map (CommRingCat.ofHom g) ≫ X.C.fromSpecStalk z = x.1
    rw [← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp,hk]
    exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk _

theorem at_place (X : CurveModel L (M N)) (w : Pt N) :
    ∃ b : Spec (CommRingCat.of ↥w.toValuationSubring) ⟶ X.C,
      spec w.toValuationSubring.subtype ≫ b = gen X ∧
      spec (residue w (degree_one w)) ≫ b = (X.pointEquivPlace.symm w).1 := by
  obtain ⟨x,rfl⟩ := X.pointEquivPlace.surjective w
  rw [Equiv.symm_apply_apply]
  exact local_curve X x

def genAJ (A : AJModel N) : Y A.J :=
  asPoint A.J (gen A.X ≫ A.β) + move (algebraMap L (M N)) (rational A.J (aj A.base))

def Pin (y : Y J) : Prop :=
  ∀ w : Pt N, ∃ a : Pts J.comm ↥w.toValuationSubring,
    move w.toValuationSubring.subtype a = y ∧
    move (residue w (degree_one w)) a = rational J (aj w)

theorem change_base (x b : Pt N) :
    difference N x b ((degree_one x).trans (degree_one b).symm) + aj b = aj x := by
  unfold aj difference
  rw [← Pic0.mk_add]
  apply congrArg Pic0.mk
  apply Subtype.ext
  change (Finsupp.single x (1 : ℤ) - Finsupp.single b 1) +
    (Finsupp.single b 1 - Finsupp.single (cuspInftyBar N) 1) =
    Finsupp.single x 1 - Finsupp.single (cuspInftyBar N) 1
  abel

theorem pinned (A : AJModel N) : Pin (genAJ A) := by
  intro w
  obtain ⟨b,hb,hc⟩ := at_place A.X w
  let t := asPoint A.J (b ≫ A.β)
  let k := residue w (degree_one w)
  let l := (algebraMap L (M N)).codRestrict w.toValuationSubring w.algebraMap_mem'
  have he : k.comp l = RingHom.id L := by
    ext1 c
    rw [RingHom.comp_apply]
    have hl := residue_eq _ (degree_one w) (l c)
    rw [hl,w.evalAt_of_mem (l c).2]
    change w.residueInv (algebraMap L w.ResidueField c) = c
    exact w.residueInv_algebraMap _
  have hx : move k t = rational A.J
      (difference N w A.base ((degree_one w).trans (degree_one A.base).symm)) := by
    have h := A.value (A.X.pointEquivPlace.symm w)
    simp only [Equiv.apply_symm_apply] at h
    rw [← hc,Category.assoc] at h
    exact h
  refine ⟨t + move l (rational A.J (aj A.base)),?_,?_⟩
  · rw [map_add,← move_comp,genAJ,← hb,Category.assoc]
    rfl
  · change move k _ = _
    rw [map_add,hx,← move_comp,he]
    have idm (q : Pts A.J.comm L) : move (RingHom.id L) q = q := by
      refine RelativeGroupLaw.AlgPoints.ext (Subtype.ext ?_)
      change Spec.map (𝟙 (CommRingCat.of L)) ≫ _ = _
      rw [Spec.map_id,Category.id_comp]
    rw [idm,← map_add,change_base]

end Fibre
end CuspDisk.Generic
