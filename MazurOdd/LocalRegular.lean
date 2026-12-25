import MazurOdd.ExactGap
/-! An alternative finite algebraic target on the integral curve.
No quantification over coefficients or Hecke operators is needed. -/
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


def RegularAtOrigin (d : TestData N p) : Prop :=
  ∀ r ∈ d.B, ∃ a b : InfRing N, IsUnit (constantCoeff (disk N p b)) ∧
    (d.f r : M N) * generic N b = generic N a

theorem clean_of_regular (d : TestData N p) (h : RegularAtOrigin d) : Clean d := by
  let K := AlgebraicClosure ℚ_[p]
  let e := (IsAlgClosed.lift (R := ℚ) (S := L) (M := K)).toRingHom
  let alg := e.toAlgebra
  apply (integral_iff_clean d K).mp
  intro r hr n _
  obtain ⟨a,b,hb,hab⟩ := h r hr
  obtain ⟨v,hv⟩ := (isUnit_iff_constantCoeff.mpr hb).exists_right_inv
  have sq (c : InfRing N) : ιP K p (disk N p c) = ιM K N (generic N c) :=
    DFunLike.congr_fun generic_square c
  have ht : IntegralAt p K (d.f r) := by
    apply (at_iff _).mpr
    refine ⟨disk N p a * v,?_⟩
    rw [map_mul,sq,← hab,map_mul,← sq, mul_assoc,← map_mul,hv,map_one,mul_one]
  exact ht n

theorem from_local_regular
    (h : ∀ (N p : ℕ) [Fact N.Prime] [Fact p.Prime],
      N = 11 ∨ 17 ≤ N → 2 < p → ∃ d : TestData N p, RegularAtOrigin d) :
    Frozen := by
  apply from_denominators
  intro N p _ _ hn ho
  obtain ⟨d,hd⟩ := h N p hn ho
  exact ⟨d,clean_of_regular d hd⟩

end Fibre
end CuspDisk.Generic
