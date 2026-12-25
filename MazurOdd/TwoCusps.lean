import MazurOdd.RigidArc
import Theorems.Thm_ModularCurve_cuspidalClass_ne_zero
/-! Detect the transformed arc at a single characteristic-zero
specialization. The integral weight-two lattice is no longer needed. -/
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
variable {A : Type} [CommRing A]

def SpecializesTo (J : JZeroNeronIdentityComponent N) (y : Y J) (D : JZero N) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (i : A →+* M N) (k : A →+* L)
    (b : Pts J.comm A), Function.Injective i ∧ move i b = y ∧ move k b = rational J D

theorem transport (a : Arc J K z) (ha : a.ι = algebraMap L K)
    (y : Y J) (h : Agrees K a.x y)
    (F : Family J) (hy : Sync (algebraMap L K) F p y)
    (i : A →+* M N) (k : A →+* L) (b : Pts J.comm A) (hb : move i b = y)
    (D : JZero N) (hk : move k b = rational J D) (t : HeckeAlg) :
    ∃ (x' : Pts J.comm (PS p)) (b' : Pts J.comm A),
      move (PowerSeries.constantCoeff (R := ℤ_[p])) x' = 0 ∧
      move (scalar p K) (move (atQ z.small).toRingHom x') =
        move (algebraMap L K) (rational J
          (heckeEvalBar (heckeOperatorsCommuteBar N) t (P.D (deg_cuspInftyBar N)))) ∧
      move k b' = rational J (heckeEvalBar (heckeOperatorsCommuteBar N) t D) ∧
      Agrees K x' (move i b') ∧ Sync (algebraMap L K) F p (move i b') := by
  induction t using MvPolynomial.induction_on with
  | C m =>
    have ep := a.at_point
    rw [ha] at ep
    refine ⟨m • a.x,m • b,by rw [map_zsmul,a.origin,smul_zero],?_,?_,?_,?_⟩
    · change move (incZ p K) _ = _
      rw [map_zsmul,map_zsmul,ep,heckeEvalBar_C,Module.End.intCast_apply,
        map_zsmul,map_zsmul]
    · rw [map_zsmul,hk,heckeEvalBar_C,Module.End.intCast_apply,map_zsmul]
    · unfold Agrees at *
      rw [map_zsmul,map_zsmul,hb,map_zsmul,h]
    · rw [map_zsmul,hb]
      exact hy.int m
  | add s t hs ht =>
    obtain ⟨x₁,b₁,h₁,e₁,k₁,g₁,w₁⟩ := hs
    obtain ⟨x₂,b₂,h₂,e₂,k₂,g₂,w₂⟩ := ht
    refine ⟨x₁+x₂,b₁+b₂,by rw [map_add,h₁,h₂,add_zero],?_,?_,?_,?_⟩
    · rw [map_add,map_add,e₁,e₂,map_add,LinearMap.add_apply,map_add,map_add]
    · rw [map_add,k₁,k₂,map_add,LinearMap.add_apply,map_add]
    · unfold Agrees at *
      rw [map_add,map_add,map_add,g₁,g₂]
    · rw [map_add]
      exact w₁.add w₂
  | mul_X t r ht =>
    obtain ⟨x',b',h₀,e',k',g',w'⟩ := ht
    let T := F r
    rw [mul_comm]
    refine ⟨T.action x',T.action b',by rw [T.natural,h₀,map_zero],?_,?_,?_,?_⟩
    · rw [T.natural,T.natural,e',← T.natural,map_mul,Module.End.mul_apply]
      exact congrArg (move (algebraMap L K)) (T.agree _)
    · rw [T.natural,k',map_mul,Module.End.mul_apply]
      exact T.agree _
    · rw [T.natural]
      exact agree_op g' T
    · rw [T.natural]
      exact w'.act r

theorem rational_injective (J : JZeroNeronIdentityComponent N) : Function.Injective (rational J) := by
  intro x y he
  exact J.pts.injective (congrArg (fun z : Pts J.comm L =>
    RelativeGroupLaw.AlgPoints.toPoint z) he)

theorem fixes_specialization (ho : 2 < p)
    (a : Arc J K z) (ha : a.ι = algebraMap L K) (y : Y J) (h : Agrees K a.x y)
    (F : Family J) (hy : Sync (algebraMap L K) F p y)
    (D : JZero N) (hd : SpecializesTo J y D) (t : HeckeAlg) (ht : IsOfFinAddOrder
      (heckeEvalBar (heckeOperatorsCommuteBar N) t (P.D (deg_cuspInftyBar N)))) :
    heckeEvalBar (heckeOperatorsCommuteBar N) t D = 0 := by
  obtain ⟨A,_,_,i,k,b,hi,hb,hk⟩ := hd
  obtain ⟨x',b',h0,he,hk',hg,hw⟩ := transport a ha y h F hy i k b hb D hk t
  have ht' : IsOfFinAddOrder (move (scalar p K) (move (atQ z.small).toRingHom x')) := by
    rw [he]
    obtain ⟨m,hm,hz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨m,hm,by rw [← map_nsmul,← map_nsmul,hz,map_zero,map_zero]⟩
  have he' := rigid_generic ho z.small z.nz _ _ hg hw h0 ht'
  have hb' : b' = 0 := point_inj J i hi (he'.trans (map_zero _).symm)
  apply rational_injective J
  rw [← hk',hb',map_zero,map_zero]

theorem two_cusps (hn : N = 11 ∨ 17 ≤ N) (ho : 2 < p)
    (a : Arc J K z) (ha : a.ι = algebraMap L K) (y : Y J) (h : Agrees K a.x y)
    (tr : Traces p y) (sp : SpecializesTo J y (cuspidalClass N)) : False := by
  obtain ⟨F,hF⟩ := sync_of_traces (algebraMap L K) y tr
  obtain ⟨_,t,_,_,ht,hfin⟩ := arithmetic_descent N hn _ (P.fixed_D (deg_cuspInftyBar N))
  have hz := fixes_specialization ho a ha y h F hF _ sp t hfin
  rw [ht] at hz
  exact cuspidalClass_ne_zero N (by simp; omega) hz

end CuspDisk.Generic
