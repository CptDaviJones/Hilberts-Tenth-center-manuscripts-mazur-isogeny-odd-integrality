import MazurOdd.GeometricInterface
import MazurOdd.SinglePrime
import Theorems.Thm_ModularCurve_arithmeticGalois_smul_cuspInftyBar

/-! Arithmetic at the oriented place. No modular parametrization is assumed here.
At every odd prime use the characteristic-zero quotient. Use specialization
only for the stronger zero conclusion, and only away from the level. -/
namespace MazurDescent
open AlgebraicCurve ModularCurve
noncomputable section
local notation "L" => AlgebraicClosure ℚ
variable {N : ℕ} [NeZero N] {ℓ : ℕ}

/-- The two equalities with j and jp are evaluations on the actual function field. -/
structure Pole (N ℓ : ℕ) [NeZero N] where
  V : ValuationSubring L
  above : V.LiesOverPrime ℓ
  x : Place L (modularFunctionFieldBar N)
  deg : x.deg = 1
  fixed : ∀ σ : L ≃ₐ[ℚ] L, arithmeticGalois (modularFunctionFieldFull N) σ • x = x
  a : L
  b : L
  ja : 0 < x.ord (jBar N - algebraMap L (modularFunctionFieldBar N) a)
  jb : 0 < x.ord (jpBar N - algebraMap L (modularFunctionFieldBar N) b)
  large : 1 < V.valuation a
  oriented : V.valuation b = V.valuation a ^ N

namespace Pole
variable (P : Pole N ℓ) (hd : (cuspInftyBar N).deg = 1)
include hd in
def D : JZero N := difference N P.x (cuspInftyBar N) (P.deg.trans hd.symm)

theorem fixed_D : ∀ σ : L ≃ₐ[ℚ] L, σ • P.D hd = P.D hd :=
  difference_fixed N _ _ _ P.fixed (arithmeticGalois_smul_cuspInftyBar N)

theorem zero_away (hℓ : ℓ.Prime) (ho : 2 < ℓ) (hn : ℓ ≠ N)
    (M : Module HeckeAlg (JZero N)) (hf : EisensteinQuotientInvariantsFiniteAt N M)
    (hs : MazurQuotientSpecialization N M) :
    eisensteinQuotientMk N M (P.D hd) = 0 := by
  obtain ⟨T, g, sp, ht, hu, h⟩ := hs ℓ hℓ hn P.V P.above
  have hi : placeDiff N P.x (cuspInftyBar N) ∈ Divisor.degZero := by
    rw [Divisor.mem_degZero,placeDiff,map_sub,Divisor.degree_single,
      Divisor.degree_single,P.deg,hd,sub_self]
  have hz : placeDiff N P.x (cuspZeroBar N) ∈ Divisor.degZero := by
    rw [Divisor.mem_degZero,placeDiff,map_sub,Divisor.degree_single,Divisor.degree_single,
      cuspZeroBar_def,Place.deg_smul,P.deg,hd,sub_self]
  have hsp := (h P.x P.a P.b hi hz P.fixed P.ja P.jb P.large).1 P.oriented
  apply SinglePrime.zero_at_odd_prime ℓ hℓ (by omega)
    ((eisensteinQuotientInvariantsFiniteAt_iff N M).mp hf) sp ht hu _ _ hsp
  have hm : eisensteinQuotientMk N M (P.D hd) ∈ rationalGroup N M :=
    ⟨P.D hd, fun σ => by rw [P.fixed_D hd σ,sub_self]; exact Submodule.zero_mem _, rfl⟩
  exact fun n => (rationalGroup N M).nsmul_mem hm n

/-- At the level, the exponent is the order of the rational group.
Away from it, the specialized equality permits exponent one. -/
def exponent (N ℓ : ℕ) [NeZero N] : ℕ :=
  if ℓ = N then Nat.card ↥(eisensteinQuotientRational N (heckeModuleBar N)) else 1

theorem descend (hℓ : ℓ.Prime) (ho : 2 < ℓ)
    (hc : HeckeOperatorsCommuteBar N)
    (hf : EisensteinQuotientInvariantsFiniteAt N (heckeModuleBar N))
    (hs : ℓ ≠ N → MazurQuotientSpecialization N (heckeModuleBar N))
    (hC : cuspidalClass N ≠ 0) :
    letI := heckeModuleBar N
    (∀ i ∈ eisensteinIdeal N, i • cuspidalClass N = 0) →
    0 < exponent N ℓ ∧
    exponent N ℓ • eisensteinQuotientMk N (heckeModuleBar N) (P.D hd) = 0 ∧
    ∃ t : HeckeAlg, eisensteinEval N t = 1 ∧ heckeEvalBar hc t ≠ 0 ∧
      heckeEvalBar hc t (cuspidalClass N) = cuspidalClass N ∧
      exponent N ℓ • heckeEvalBar hc t (P.D hd) = 0 := by
  let := heckeModuleBar N
  intro hi
  have h : 0 < exponent N ℓ ∧
      exponent N ℓ • eisensteinQuotientMk N (heckeModuleBar N) (P.D hd) = 0 := by
    unfold exponent
    split
    · obtain ⟨hp,hk⟩ := finite_exponent N (heckeModuleBar N) hf
      exact ⟨hp,hk _ ⟨P.D hd,fun σ => by
        rw [P.fixed_D hd σ,sub_self]; exact Submodule.zero_mem _,rfl⟩⟩
    · next hn =>
      exact ⟨Nat.one_pos, by rw [one_nsmul]; exact P.zero_away hd hℓ ho hn _ hf (hs hn)⟩
  obtain ⟨t,ht,htD⟩ := lift_exponent N (heckeModuleBar N) (P.D hd) _ h.2
  have hi' : t-1 ∈ eisensteinIdeal N := by
    apply (mem_eigenIdeal_iff _ _).mpr
    change eisensteinEval N (t-1) = 0
    rw [map_sub,map_one,ht,sub_self]
  have hfix := hi _ hi'
  rw [sub_smul,one_smul,sub_eq_zero,heckeModuleBar_smul_def hc] at hfix
  rw [heckeModuleBar_smul_def hc] at htD
  refine ⟨h.1,h.2,t,ht,?_,hfix,htD⟩
  intro he
  rw [he,LinearMap.zero_apply] at hfix
  exact hC hfix.symm

end Pole
end
end MazurDescent
