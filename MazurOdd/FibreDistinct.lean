import MazurOdd.PointSpec
/-! Different embeddings of the upper field have distinct reductions
away from a finite set of base places. -/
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

variable {n : ℕ} [NeZero n]

theorem ev_distinct (i k : M n →ₐ[L] Closure N) (hne : i ≠ k) :
    ∀ᶠ v : Pt N in cofinite, ∀ w : Pt n, Above v i w → Above v k w → False := by
  obtain ⟨x,hx⟩ : ∃ x, i x ≠ k x := by
    by_contra! h
    exact hne (AlgHom.ext h)
  filter_upwards [ev_any (i x),ev_unit _ (sub_ne_zero.mpr hx)] with v h h₀ w hi hk
  let a := (⟨x,(hi.mem x).mp h⟩ : w.toValuationSubring)
  apply h₀ (hi.lift a - hk.lift a) rfl
  rw [map_sub,hi.res,hk.res,sub_self]

theorem ev_separate (b : M N →ₐ[L] M n) (hb : b.toRingHom.IsIntegral)
    (S : Finset (M n →ₐ[L] Closure N)) (hS : ∀ i, i ∈ S ↔ i.comp b = inclusion N) :
    ∀ᶠ v : Pt N in cofinite, ∃ W : (M n →ₐ[L] Closure N) → Pt n,
      Set.InjOn W (S : Set _) ∧ ∀ i ∈ S, Above v i (W i) ∧ (W i).restrictAlong b hb = v := by
  have he : ∀ᶠ v : Pt N in cofinite, ∀ i ∈ S, ∀ k ∈ S, i ≠ k →
      ∀ w : Pt n, Above v i w → Above v k w → False := by
    apply (eventually_all_finset S).mpr
    intro i _
    apply (eventually_all_finset S).mpr
    intro k _
    by_cases h : i = k
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    · exact (ev_distinct i k h).mono fun _ hv _ => hv
  filter_upwards [he] with v hv
  have hh (i : M n →ₐ[L] Closure N) : ∃ w, i ∈ S → Above v i w := by
    by_cases h : i ∈ S
    · obtain ⟨w,hw⟩ := above_exists v b i ((hS i).mp h)
      exact ⟨w,fun _ => hw⟩
    · exact ⟨cuspInftyBar n,fun h' => (h h').elim⟩
  choose W hW using hh
  refine ⟨W,?_,?_⟩
  · intro i hi k hk hik
    by_contra hne
    exact hv i hi k hk hne (W k) (hik ▸ hW i hi) (hW k hk)
  · intro i hi
    have h := (hW i hi).restrict b hb
    rw [(hS i).mp hi] at h
    exact ⟨hW i hi,h.unique (.base v)⟩

end Fibre
end CuspDisk.Generic
