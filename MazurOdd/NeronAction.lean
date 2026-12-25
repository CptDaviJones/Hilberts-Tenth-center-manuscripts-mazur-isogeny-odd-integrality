import MazurOdd.SpanZero
import Definitions.Def_ModularCurve_JZeroNeronIdentityComponent
import Theorems.Thm_ModularCurve_heckeOperatorsCommuteBar
/-! Genuine integral endomorphisms acting on arcs, including the bad prime. -/
noncomputable section
namespace CuspDisk.Neron
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open GoodReductionJacobian.RelativeGroupLaw
open ModularCurve AlgebraicCurve NeronModelInfra CuspDisk.Points CuspDisk.Shrink
open scoped Classical
variable {N p : ℕ} [Fact N.Prime] [Fact p.Prime] {q : ℤ_[p]}
variable {A B : Type} [CommRing A] [CommRing B]
variable {M : JZeroNeronIdentityComponent N}

def rational (M : JZeroNeronIdentityComponent N) :
    JZero N →+ Pts M.comm (AlgebraicClosure ℚ) :=
  AddMonoidHom.mk' (fun y => AlgPoints.ofPoint (M.pts y)) fun x y =>
    AlgPoints.ext (M.pts_add x y)

def act (φ : SchemeHomOver M.g M.g) (x : Pts M.comm A) : Pts M.comm A :=
  AlgPoints.ofPoint (NeronModelInfra.schemeHomOverComp (AlgPoints.toPoint x) φ)

structure Operator (M : JZeroNeronIdentityComponent N) (t : HeckeAlg) where
  φ : SchemeHomOver M.g M.g
  add : ∀ {A : Type} [CommRing A] (x y : Pts M.comm A),
    act (M := M) φ (x+y) = act (M := M) φ x + act (M := M) φ y
  agree : ∀ y : JZero N, act (M := M) φ (rational M y) =
    rational M (heckeEvalBar (heckeOperatorsCommuteBar N) t y)

theorem operator_exists (M : JZeroNeronIdentityComponent N) (t : HeckeAlg) :
    Nonempty (Operator M t) := by
  let := heckeModuleBar N
  obtain ⟨φ,hφ,h⟩ := M.hecke t
  refine ⟨⟨φ,?_,?_⟩⟩
  · intro A _ x y
    exact AlgPoints.ext (hφ _ (AlgPoints.toPoint x) (AlgPoints.toPoint y))
  · intro y
    rw [← heckeModuleBar_smul_def]
    exact AlgPoints.ext (Subtype.ext (h y).symm)

variable {t : HeckeAlg}
def Operator.action (T : Operator M t) : Pts M.comm A →+ Pts M.comm A :=
  AddMonoidHom.mk' (act (M := M) T.φ) T.add

theorem Operator.natural (T : Operator M t) (a : A →+* B) (x : Pts M.comm A) :
    move a (T.action x) = T.action (move a x) := by
  refine AlgPoints.ext (Subtype.ext ?_)
  exact (Category.assoc (Spec.map (CommRingCat.ofHom a)) (AlgPoints.toPoint x).1 T.φ.1).symm

theorem Operator.velocity_eq (T : Operator M t) (x : Pts M.comm (PS p)) :
    velocity (T.action x) = T.action (velocity x) := by
  rw [velocity,AddMonoidHom.sub_apply,AddMonoidHom.sub_apply,T.natural,T.natural,map_sub]

theorem Operator.endpoint (T : Operator M t) (hq : ‖q‖ < 1)
    (x : Pts M.comm (PS p)) (i : ℤ_[p] →+* B) (ι : AlgebraicClosure ℚ →+* B)
    (D : JZero N)
    (he : move i (move (atQ hq).toRingHom x) = move ι (rational M D)) :
    move i (move (atQ hq).toRingHom (T.action x)) =
    move ι (rational M (heckeEvalBar (heckeOperatorsCommuteBar N) t D)) := by
  rw [T.natural,T.natural,he,← T.natural]
  exact congrArg (move ι) (T.agree D)

theorem Operator.torsion (T : Operator M t) (hq : ‖q‖ < 1)
    (x : Pts M.comm (PS p)) (i : ℤ_[p] →+* B) (ι : AlgebraicClosure ℚ →+* B)
    (D : JZero N)
    (he : move i (move (atQ hq).toRingHom x) = move ι (rational M D))
    (ht : IsOfFinAddOrder (heckeEvalBar (heckeOperatorsCommuteBar N) t D)) :
    IsOfFinAddOrder (move i (move (atQ hq).toRingHom (T.action x))) := by
  rw [T.endpoint hq x i ι D he]
  obtain ⟨m,hm,hz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m,hm,by rw [← map_nsmul,← map_nsmul,hz,map_zero,map_zero]⟩

end CuspDisk.Neron
