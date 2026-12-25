import MazurOdd.AffineGen
/-! Compare the two chart maps to the integral curve on their common chart. -/
noncomputable section
namespace CuspDisk.Generic.Fibre
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open NeronModelInfra GoodReductionJacobian ModularCurve AlgebraicGeometry.RelPicard
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve IsLocalRing CuspDisk.Infinity CuspDisk.Neron
open StablePlace MazurDescent CuspDisk.Points CuspDisk.Shrink
open scoped Classical
variable {N p : ℕ} [Fact N.Prime] [Fact p.Prime]
open AlgebraicCurve.TwoChartIntegralModel
set_option maxHeartbeats 2400000
def genericFin (N : ℕ) [Fact N.Prime] :
    ↥(chartAlgFin ℤ (F N) (IgusaScheme.jFull N)) →+* M N :=
  (embedF N).comp (chartAlgFin ℤ (F N) (IgusaScheme.jFull N)).val.toRingHom

theorem compose_spec {U V W : CommRingCat.{0}} (f : U ⟶ V) (g : V ⟶ W) (h : U ⟶ W)
    (e : ∀ a : U, g (f a) = h a) : Spec.map g ≫ Spec.map f = Spec.map h :=
  (Spec.map_comp f g).symm.trans (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext e)))

theorem glue_chart {A B : Type} [Field A] [Algebra ℤ A] [Field B] (f : A →+* B)
    (j : A) [Fact (j ≠ 0)] :
    spec (f.comp (chartAlgFin ℤ A j).val.toRingHom) ≫ ιFin ℤ A j =
    spec (f.comp (chartAlgInf ℤ A j).val.toRingHom) ≫ ιInf ℤ A j := by
  let g := f.comp (chartAlgMid ℤ A j).val.toRingHom
  have ha : spec g ≫ fFin ℤ A j = spec (f.comp (chartAlgFin ℤ A j).val.toRingHom) := by
    exact compose_spec _ _ _ (fun _ => rfl)
  have hb : spec g ≫ fInf ℤ A j = spec (f.comp (chartAlgInf ℤ A j).val.toRingHom) := by
    exact compose_spec _ _ _ (fun _ => rfl)
  exact (congrArg (· ≫ ιFin ℤ A j) ha.symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (spec g ≫ ·) (glue_condition ℤ A j)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ ιInf ℤ A j) hb))))


end CuspDisk.Generic.Fibre
