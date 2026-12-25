import MazurOdd.PullOperator
/-! Reduction from every Hecke polynomial to the trace identity for the
prime correspondences, including the generator at the level. There is
no hypothesis that J admits a stable affine neighbourhood. -/
noncomputable section
namespace CuspDisk.Generic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open ModularCurve AlgebraicCurve StablePlace CuspDisk.Infinity CuspDisk.Shrink
open CuspDisk.Points CuspDisk.Neron PowerSeries TrivSqZeroExt
open scoped KaehlerDifferential Classical
variable {N p : ℕ} [Fact N.Prime] [Fact p.Prime] {K : Type} [Field K]
variable [Algebra ℚ_[p] K] [Algebra L K]
variable {J : JZeroNeronIdentityComponent N}
open MazurDescent
variable {P : Pole N p} {z : Parameter P}

theorem iterate (a : Arc J K z) (ha : a.ι = algebraMap L K)
    (y : Y J) (h : Agrees K a.x y) (traces : Traces p y) (t : HeckeAlg) :
    ∃ (x' : Pts J.comm (PS p)) (y' : Y J),
      move (PowerSeries.constantCoeff (R := ℤ_[p])) x' = 0 ∧
      move (scalar p K) (move (atQ z.small).toRingHom x') =
        move (algebraMap L K) (rational J
          (heckeEvalBar (heckeOperatorsCommuteBar N) t (P.D (deg_cuspInftyBar N)))) ∧
      Agrees K x' y' ∧
      ∀ w ∈ space J p, ∀ f : Lat N, w y = omega N f → w y' = omega N (t • f) := by
  induction t using MvPolynomial.induction_on with
  | C m =>
    have e : (MvPolynomial.C m : HeckeAlg) = (m : HeckeAlg) := by
      rw [← MvPolynomial.algebraMap_eq,eq_intCast]
    have ep := a.at_point
    rw [ha] at ep
    refine ⟨m • a.x,m • y,by rw [map_zsmul,a.origin,smul_zero],?_,?_,?_⟩
    · change move (incZ p K) _ = _
      rw [map_zsmul,map_zsmul,ep,heckeEvalBar_C,Module.End.intCast_apply,
        map_zsmul,map_zsmul]
    · unfold Agrees at *
      rw [map_zsmul,map_zsmul,h]
    · intro w _ f hf
      rw [e,Int.cast_smul_eq_zsmul,map_zsmul,map_zsmul,hf]
  | add s t hs ht =>
    obtain ⟨x₁,y₁,h₁,e₁,g₁,w₁⟩ := hs
    obtain ⟨x₂,y₂,h₂,e₂,g₂,w₂⟩ := ht
    refine ⟨x₁+x₂,y₁+y₂,by rw [map_add,h₁,h₂,add_zero],?_,?_,?_⟩
    · rw [map_add,map_add,e₁,e₂,map_add,LinearMap.add_apply,map_add,map_add]
    · unfold Agrees at *
      rw [map_add,map_add,g₁,g₂]
    · intro w hw f hf
      rw [map_add,w₁ w hw f hf,w₂ w hw f hf,add_smul,map_add]
  | mul_X t r ht =>
    obtain ⟨x',y',h₀,e',g',w'⟩ := ht
    obtain ⟨T,hT⟩ := trace_all y traces r
    rw [mul_comm]
    refine ⟨T.action x',T.action y',by rw [T.natural,h₀,map_zero],?_,?_,?_⟩
    · rw [T.natural,T.natural,e',← T.natural,map_mul,Module.End.mul_apply]
      exact congrArg (move (algebraMap L K)) (T.agree _)
    · unfold Agrees at *
      rw [T.natural,T.natural,g']
    · intro w hw f hf
      rw [mul_comm,mul_smul]
      exact w' _ (space_comp T hw) (heckeGen r • f)
        (by rw [AddMonoidHom.comp_apply,hT w hw,hf,omega_gen])

end CuspDisk.Generic
