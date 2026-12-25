import MazurOdd.AtCuspPrime
import MazurOdd.IntegralAJ
/-! Specialize the geometric extension to the actual local ring.
The parameter p is arbitrary and may be the level N. -/
noncomputable section
namespace CuspDisk.Generic.Fibre
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open NeronModelInfra GoodReductionJacobian ModularCurve AlgebraicGeometry.RelPicard
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve IsLocalRing CuspDisk.Infinity CuspDisk.Neron
open StablePlace MazurDescent CuspDisk.Points CuspDisk.Shrink
open scoped Classical
variable {N p : ℕ} [Fact N.Prime] [Fact p.Prime]
open P2MW.S_ModularCurve_exists_dRModelPackage_ffPin
open AlgebraicCurve.TwoChartIntegralModel
set_option maxHeartbeats 550000


def stalkPoint (N p : ℕ) [Fact N.Prime] [Fact p.Prime] :
    Spec (CommRingCat.of (Stalk N p)) ⟶ DRModel N :=
  Spec.map (CommRingCat.ofHom (algebraMap (InfRing N) (Stalk N p))) ≫
    ιInf ℤ (F N) (IgusaScheme.jFull N)

theorem stalk_generic :
    spec (toField N p) ≫ stalkPoint N p = genericPt N := by
  unfold stalkPoint genericPt spec
  rw [← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp,field_comp]

theorem stalk_origin (a : Spec (CommRingCat.of (Stalk N p)) ⟶ Spec (CommRingCat.of ℤ)) :
    stalkPoint N p (closedPoint (Stalk N p)) =
      (a ≫ Spec.map (CommRingCat.ofHom (epsRing N)) ≫
        ιInf ℤ (F N) (IgusaScheme.jFull N)) (closedPoint (Stalk N p)) := by
  let i := Spec.map (CommRingCat.ofHom (toOrigin N p))
  have hi : i (closedPoint ℤ_[p]) = closedPoint (Stalk N p) :=
    IsLocalRing.comap_closedPoint (toOrigin N p)
  have he : i ≫ stalkPoint N p =
      i ≫ a ≫ Spec.map (CommRingCat.ofHom (epsRing N)) ≫
        ιInf ℤ (F N) (IgusaScheme.jFull N) := by
    have hc : i ≫ a = specMap ℤ ℤ_[p] := specZIsTerminal.hom_ext _ _
    rw [← Category.assoc i a,hc]
    unfold stalkPoint i specMap
    rw [← Category.assoc,← Category.assoc,← Spec.map_comp,← Spec.map_comp,
      ← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp,origin_comp,eval_eq]
  rw [← hi,← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,he]

theorem uniform_stalk (N : ℕ) [Fact N.Prime] (hn : N = 11 ∨ 17 ≤ N) :
    ∃ B : AJModel N, ∀ (p : ℕ) [Fact p.Prime],
      ∃ y : Pts B.J.comm (Stalk N p), move (toField N p) y = genAJ B := by
  obtain ⟨B,hB⟩ := integral_exists N hn
  refine ⟨B,?_⟩
  intro p _
  exact hB (toField N p) (stalkPoint N p) (stalk_origin (N := N) (p := p) _) stalk_generic

theorem stalk_extension (N p : ℕ) [Fact N.Prime] [Fact p.Prime] (hn : N = 11 ∨ 17 ≤ N) :
    ∃ B : AJModel N, ∃ y : Pts B.J.comm (Stalk N p), move (toField N p) y = genAJ B := by
  obtain ⟨B,hB⟩ := uniform_stalk N hn
  exact ⟨B,hB p⟩

theorem stalk_square (K : Type) [Field K] [Algebra ℚ_[p] K] [Algebra L K] :
    (ιP K p).comp (toDisk N p) = (ιM K N).comp (toField N p) := by
  apply IsLocalization.ringHom_ext (cuspPrime N p).primeCompl
  rw [RingHom.comp_assoc,RingHom.comp_assoc,disk_comp,field_comp,generic_square]

theorem stalk_zero (A : AJModel N) (y : Pts A.J.comm (Stalk N p))
    (h : move (toField N p) y = genAJ A) : move (toOrigin N p) y = 0 := by
  let K := AlgebraicClosure ℚ_[p]
  let e := (IsAlgClosed.lift (R := ℚ) (S := L) (M := K)).toRingHom
  let alg := e.toAlgebra
  have ha : Agrees K (move (toDisk N p) y) (genAJ A) := by
    unfold Agrees
    rw [← h,← move_comp,← move_comp,stalk_square]
  rw [toOrigin,move_comp]
  exact origin_from_generic _ _ (pinned A) ha


end CuspDisk.Generic.Fibre
