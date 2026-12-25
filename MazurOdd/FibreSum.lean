import MazurOdd.PointSpec
import Theorems.Thm_AlgebraicCurve_Divisor_pushforwardAlong_single_one_of_isAlgClosed
/-! An unramified fibre can be recognized by counting distinct
specializations of embeddings. Multiplicities are proved by degree. -/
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

theorem exists_embeddings (b : M N →ₐ[L] M n) (hf : FiniteAlong L b) :
    ∃ S : Finset (M n →ₐ[L] Closure N),
      S.card = finrankAlong L b ∧ (∀ i, i ∈ S ↔ i.comp b = inclusion N) := by
  let := algebraAlong b
  have := isScalarTower_along b
  have : FiniteDimensional (M N) (M n) := hf
  have : Algebra.IsSeparable (M N) (M n) := finite_sep b hf
  let u := fun t : M n →ₐ[M N] Closure N => t.restrictScalars L
  refine ⟨Finset.univ.image u,?_,?_⟩
  · rw [Finset.card_image_of_injective _ (AlgHom.restrictScalars_injective L),
      Finset.card_univ,AlgHom.card]
    rfl
  · intro i
    rw [Finset.mem_image]
    constructor
    · rintro ⟨t,_,rfl⟩
      ext x
      exact t.commutes x
    · intro h
      let t : M n →ₐ[M N] Closure N :=
        { i.toRingHom with commutes' := fun x => DFunLike.congr_fun h x }
      exact ⟨t,Finset.mem_univ _,AlgHom.ext fun _ => rfl⟩

theorem deg_zero (D : Divisor L (M n)) (hd : Divisor.degree D = 0)
    (h : ∀ w, 0 ≤ D w) : D = 0 := by
  have he : Divisor.degree D = ∑ w ∈ D.support, D w := by
    calc
      _ = Divisor.degree (∑ w ∈ D.support, Finsupp.single w (D w)) := by
        exact congrArg Divisor.degree (Finsupp.sum_single D).symm
      _ = _ := by simp only [map_sum,Divisor.degree_single,degree_one,Nat.cast_one,mul_one]
  rw [he] at hd
  ext w
  rw [Finsupp.zero_apply]
  by_cases hw : w ∈ D.support
  · exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h i)).mp hd w hw
  · exact Finsupp.notMem_support_iff.mp hw

theorem positive_ram (b : M N →ₐ[L] M n) (hb : b.toRingHom.IsIntegral) (w : Pt n) :
    0 < w.ramificationIndexAlong b := by
  let := algebraAlong b
  have := isIntegral_along b hb
  exact Place.ramificationIndex_pos (F := M N) w

variable {ι : Type}
theorem sum_bound (S : Finset ι) (W : ι → Pt n) (hi : Set.InjOn W (S : Set _))
    (D : Divisor L (M n)) (h : ∀ w, 0 ≤ D w) (h₁ : ∀ i ∈ S, 1 ≤ D (W i))
    (w : Pt n) : (∑ i ∈ S, Finsupp.single (W i) (1 : ℤ)) w ≤ D w := by
  rw [Finsupp.finset_sum_apply]
  by_cases he : ∃ i ∈ S, W i = w
  · obtain ⟨i,hiS,rfl⟩ := he
    rw [Finset.sum_eq_single_of_mem i hiS,Finsupp.single_eq_same]
    · exact h₁ i hiS
    · intro j hj hji
      exact Finsupp.single_eq_of_ne (fun h => hji (hi hj hiS h.symm))
  · push Not at he
    rw [Finset.sum_eq_zero (fun i h => Finsupp.single_eq_of_ne (Ne.symm (he i h)))]
    exact h w

variable [HasPrincipalDivisors L (M n)]
theorem fibre_sum (b : M N →ₐ[L] M n) (hb : b.toRingHom.IsIntegral)
    (hfi : FundamentalIdentityAlong L b hb) (v : Pt N) (S : Finset ι) (W : ι → Pt n)
    (hc : S.card = finrankAlong L b) (hi : Set.InjOn W (S : Set _))
    (hr : ∀ i ∈ S, (W i).restrictAlong b hb = v) :
    Divisor.pullbackAlong b hb (Finsupp.single v 1) =
      ∑ i ∈ S, Finsupp.single (W i) 1 := by
  apply sub_eq_zero.mp
  apply deg_zero
  · rw [map_sub,Divisor.degree_pullbackAlong b hb hfi]
    simp [map_sum,Divisor.degree_single,degree_one,hc]
  · intro w
    rw [Finsupp.sub_apply,sub_nonneg]
    apply sum_bound S W hi
    · intro z
      rw [Divisor.pullbackAlong_apply,Finsupp.single_apply]
      split <;> simp
    · intro i h
      rw [Divisor.pullbackAlong_apply,hr i h,Finsupp.single_eq_same,mul_one]
      exact_mod_cast positive_ram b hb (W i)

end Fibre
end CuspDisk.Generic
