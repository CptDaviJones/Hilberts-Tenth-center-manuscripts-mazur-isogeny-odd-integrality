import MazurOdd.FibreClass
/-! The Hecke identity at the geometric generic point is deduced by
specialization to a cofinite family of ordinary places. The constant
term is the correction incurred by taking infinity as base point. -/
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

variable {n : ℕ} [NeZero n] [HasPrincipalDivisors L (M n)]
variable (a b : M N →ₐ[L] M n) (ha : a.toRingHom.IsIntegral) (hb : b.toRingHom.IsIntegral)
variable (hf : FiniteAlong L a) (hI : FundamentalIdentityAlong L b hb) (hN : NormFormulaAlong L a hf)

def Specializes (y : Y J) : Prop :=
  ∀ i : M N →ₐ[L] Closure N, ∀ᶠ v : Pt N in cofinite, ∀ w : Pt N, Above v i w →
    Sp v (move i.toRingHom y) (rational J (aj w))

include hf hI hN in
theorem generic_action (hf' : FiniteAlong L b) (t : HeckeAlg)
    (ht : ∀ D, heckeEvalBar (heckeOperatorsCommuteBar N) t D =
      Pic0.correspondence b a hb ha hI hf hN D)
    (y : Y J) (hy : Specializes y)
    (T : Operator J t) :
    ∃ (S : Finset (M n →ₐ[L] Closure N)) (c : Pts J.comm L),
      (∀ σ, σ ∈ S ↔ σ.comp b = inclusion N) ∧
      move (inclusion N).toRingHom (T.action y) =
      (∑ σ ∈ S, move (σ.comp a).toRingHom y) + move (algebraMap L (Closure N)) c := by
  obtain ⟨S,hc,hS⟩ := exists_embeddings b hf'
  refine ⟨S,rational J (correction a b ha hb),hS,?_⟩
  apply generic_eq
  have he : ∀ᶠ v : Pt N in cofinite, ∀ σ ∈ S, ∀ w : Pt N, Above v (σ.comp a) w →
      Sp v (move (σ.comp a).toRingHom y) (rational J (aj w)) :=
    (eventually_all_finset S).mpr fun σ _ => hy _
  filter_upwards [ev_separate b hb S hS,hy (inclusion N),he] with v hv hbase hs
  obtain ⟨W,hw,hh⟩ := hv
  refine ⟨rational J (heckeEvalBar (heckeOperatorsCommuteBar N) t (aj v)),?_,?_⟩
  · have h := (hbase v (Above.base v)).act T
    rw [T.natural]
    have eg : T.action (rational J (aj v)) = rational J (heckeEvalBar (heckeOperatorsCommuteBar N) t (aj v)) := T.agree _
    rw [eg] at h
    exact h
  · rw [ht,picard_sum a b ha hb hf hI hN v S W hc hw (fun i hi => (hh i hi).2),
      map_add,map_sum]
    refine Sp.add (Sp.sum S _ _ ?_) (Sp.const _ _)
    intro σ hσ
    exact hs σ hσ _ ((hh σ hσ).1.restrict a ha)

theorem orbital_of_specializes (y : Y J) (hy : Specializes y) (r : Nat.Primes) (T : Operator J (heckeGen r)) :
    Orbital y r T := by
  let : Fact r.val.Prime := ⟨r.2⟩
  let : NeZero r.val := ⟨r.2.ne_zero⟩
  obtain ⟨ha,hb,hp,hf,hI,hN⟩ := heckeInputsAlong_of_prime L N r.val
  refine generic_action (n := N*r.val) (heckeAlphaBar L N r.val) (heckeBetaBar L N r.val)
    ha hb hf hI hN (finiteAlong_heckeBetaBar_of_prime L N r.val) _ ?_ y hy T
  intro D
  rw [heckeEvalBar_heckeGen,heckeOperatorBar_apply,heckeOperatorAlong_eq ha hb hI hf hN]
  rfl

theorem point_sums (y : Y J) (hy : Specializes y) :
    PointSums y := by
  intro r
  obtain ⟨T⟩ := operator_exists J (heckeGen r)
  exact ⟨T,orbital_of_specializes y hy r T⟩

theorem of_full (d : Neighbourhood J p) (hd : Full d) : AlgebraicInput N p :=
  ⟨J,d,hd _ _ (at_zero N),fun y hy => point_sums y (ev_sp d hd y hy)⟩

theorem full_conditional
    (geo : ∀ (N p : ℕ) [Fact N.Prime] [Fact p.Prime],
      N = 11 ∨ 17 ≤ N → 2 < p →
      ∃ (J : JZeroNeronIdentityComponent N) (d : Neighbourhood J p), Full d) :
    MazurDescent.Frozen := by
  apply from_points
  intro N p _ _ hn ho
  obtain ⟨J,d,h⟩ := geo N p hn ho
  exact of_full d h

end Fibre
end CuspDisk.Generic
