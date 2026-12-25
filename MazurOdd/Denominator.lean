import MazurOdd.GaloisData
/-! An entirely rational formulation of the coordinate denominator bound. -/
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


def ratCoeff (d : TestData N p) (r : d.C.R) (n : ℕ) : ℚ :=
  (rational_coeff d r n).choose

theorem ratCoeff_spec (d : TestData N p) (r : d.C.R) (n : ℕ) :
    algebraMap ℚ L (ratCoeff d r n) = (fieldIncl N (d.f r)).coeff n :=
  (rational_coeff d r n).choose_spec

def Clean (d : TestData N p) : Prop :=
  ∀ r ∈ d.B, ∀ n : ℕ, 0 < n → ¬p ∣ (ratCoeff d r n).den

theorem integral_iff_clean (d : TestData N p) (K : Type) [Field K]
    [CharZero K] [Algebra ℚ_[p] K] [Algebra L K] :
    PositiveIntegral d K ↔ Clean d := by
  have eq (r : d.C.R) (n : ℕ) :
      algebraMap L K ((fieldIncl N (d.f r)).coeff n) =
        algebraMap ℚ_[p] K ((ratCoeff d r n : ℚ) : ℚ_[p]) := by
    rw [← ratCoeff_spec d r n]
    simp
  constructor
  · intro h r hr n hn
    obtain ⟨z,hz⟩ := h r hr n hn
    rw [eq] at hz
    have e : (z : ℚ_[p]) = ratCoeff d r n := (algebraMap ℚ_[p] K).injective hz
    apply Rat.padicValuation_le_one_iff.mp
    apply (Padic.norm_rat_le_one_iff_padicValuation_le_one p).mp
    rw [← e]
    exact z.2
  · intro h r hr n hn
    rw [eq]
    exact ⟨⟨_,Padic.norm_rat_le_one (h r hr n hn)⟩,rfl⟩

def DenominatorInput : Prop :=
  ∀ (N p : ℕ) [Fact N.Prime] [Fact p.Prime],
    N = 11 ∨ 17 ≤ N → 2 < p → ∃ d : TestData N p, Clean d

theorem from_denominators (h : DenominatorInput) : Frozen := by
  apply from_coefficients
  intro N p _ _ hn ho
  obtain ⟨d,hd⟩ := h N p hn ho
  let K := AlgebraicClosure ℚ_[p]
  let e := (IsAlgClosed.lift (R := ℚ) (S := L) (M := K)).toRingHom
  let a := e.toAlgebra
  exact ⟨d,a,(integral_iff_clean d K).mpr hd⟩

end Fibre
end CuspDisk.Generic
