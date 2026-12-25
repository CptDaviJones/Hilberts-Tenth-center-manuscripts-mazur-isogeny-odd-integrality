import MazurOdd.Denominator
/-! For a fixed pinned Abel--Jacobi model, the denominator condition
is also necessary. Thus the choice of affine generators cannot help
or hurt the condition. -/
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


theorem clean_of_agrees (d : TestData N p)
    (K : Type) [Field K] [CharZero K] [Algebra ℚ_[p] K] [Algebra L K]
    (x : Pts d.A.J.comm (PS p)) (h : Agrees K x (genAJ d.A)) : Clean d := by
  have hx := origin_from_generic x _ (pinned d.A) h
  obtain ⟨f,hf⟩ := lift_of_map d.C.j (PowerSeries.constantCoeff (R := ℤ_[p])) x d.C.e
    (hx.trans d.C.unit.symm)
  unfold Agrees at h
  rw [← hf,← d.start,move_pt,move_pt] at h
  have hh := Points.inj d.C.j h
  apply (integral_iff_clean d K).mp
  intro r _ n _
  have g : IntegralAt p K (d.f r) := (at_iff _).mpr ⟨f r,DFunLike.congr_fun hh r⟩
  exact g n

theorem clean_iff_extends (d : TestData N p) : Clean d ↔ Extends p (genAJ d.A) := by
  let K := AlgebraicClosure ℚ_[p]
  constructor
  · intro hd
    let e := (IsAlgClosed.lift (R := ℚ) (S := L) (M := K)).toRingHom
    let a := e.toAlgebra
    exact lift_of_positive d ((integral_iff_clean d K).mpr hd)
  · rintro ⟨x,g,hg,he⟩
    have h0 : ‖(0 : ℤ_[p])‖ < 1 := by simp
    obtain ⟨e,h⟩ := moved K h0 x _ g hg he
    rw [sh,translate_zero,at_origin] at h
    have hi : (ιP K p).comp (AlgHom.id ℤ_[p] (PS p)).toRingHom = ιP K p := rfl
    rw [hi] at h
    exact clean_of_agrees d K x h

end Fibre
end CuspDisk.Generic
