import MazurOdd.FibreAction
import MazurOdd.CurvePin
/-! Unconditional prime traces on a genuine generic Abel--Jacobi point. -/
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


theorem Pin.sp {y : Y J} (h : Pin y) (v w : Pt N) (i : M N →ₐ[L] Closure N)
    (hi : Above v i w) : Sp v (move i.toRingHom y) (rational J (aj w)) := by
  obtain ⟨x,hx,hk⟩ := h w
  refine ⟨move hi.lift x,?_,?_⟩
  · rw [← hx,← move_comp,← move_comp]
    rfl
  · have eq : (red v).comp hi.lift = (toκ v).comp (residue w (degree_one w)) := by
      ext1 r
      rw [RingHom.comp_apply,RingHom.comp_apply,hi.res]
      exact congrArg (toκ v) (residue_eq _ _ r).symm
    rw [← hk,← move_comp,← move_comp,eq]

theorem Pin.traces {y : Y J} (h : Pin y) (p : ℕ) [Fact p.Prime] : Traces p y :=
  traces_of_points p y (point_sums y (fun i => Eventually.of_forall fun v w => h.sp v w i))

theorem Pin.zero {y : Y J} (h : Pin y) : SpecializesTo J y (cuspidalClass N) := by
  obtain ⟨x,hx,hk⟩ := h (cuspZeroBar N)
  exact ⟨_,inferInstance,inferInstance,_,_,x,fun _ _ h' => Subtype.ext h',hx,hk⟩

theorem actual_hecke (N : ℕ) [Fact N.Prime] (hn : N = 11 ∨ 17 ≤ N) :
    ∃ (J : JZeroNeronIdentityComponent N) (y : Y J),
      Pin y ∧ SpecializesTo J y (cuspidalClass N) ∧ PointSums y ∧
        ∀ p : ℕ, ∀ [Fact p.Prime], Traces p y := by
  obtain ⟨A⟩ := model_exists N hn
  have h := pinned A
  exact ⟨A.J,genAJ A,h,h.zero,point_sums _ (fun i => Eventually.of_forall fun v w => h.sp v w i),
    fun p _ => h.traces p⟩

end Fibre
end CuspDisk.Generic
