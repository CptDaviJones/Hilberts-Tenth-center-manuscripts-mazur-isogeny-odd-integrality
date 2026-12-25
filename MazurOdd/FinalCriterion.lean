import MazurOdd.CoeffLift
/-! Final criterion in terms of strictly positive coefficients.
The list of functions is finite, not the list of coefficients. -/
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


structure TestData (N p : ℕ) [Fact N.Prime] [Fact p.Prime] where
  A : AJModel N
  C : Chart A.J.comm p
  f : C.R →+* ↥(O N)
  B : Finset C.R
  start : pt C.j A.J.comm ((O N).subtype.comp f) = genAJ A
  origin : pt C.j A.J.comm ((residue (cuspInftyBar N) (degree_one _)).comp f) = 0
  gens : Algebra.adjoin ℤ (B : Set C.R) = ⊤

theorem finite_data (N p : ℕ) [Fact N.Prime] [Fact p.Prime] (hn : N = 11 ∨ 17 ≤ N) :
    Nonempty (TestData N p) := by
  obtain ⟨A⟩ := model_exists N hn
  obtain ⟨C⟩ := Points.chart_exists A.J.comm p
  obtain ⟨f,he,h0⟩ := chart_values _ (pinned A) C
  obtain ⟨B,hB⟩ := finite_generators C
  exact ⟨⟨A,C,f,B,he,h0,hB⟩⟩

variable [Algebra ℚ_[p] K] [Algebra L K]
theorem constant_integral (d : TestData N p) (r : d.C.R) :
    scalar p K (d.C.e r) = algebraMap L K ((fieldIncl N (d.f r)).coeff 0) := by
  rw [← coeff_at_zero]
  let a := (residue (cuspInftyBar N) (degree_one _)).comp d.f
  have hh : (scalar p K).comp d.C.e = (algebraMap L K).comp a := by
    apply Points.inj d.C.j (hc := d.A.J.comm)
    rw [← move_pt,← move_pt,d.C.unit,show pt d.C.j d.A.J.comm a = 0 from d.origin,map_zero,map_zero]
  exact DFunLike.congr_fun hh r

def PositiveIntegral (d : TestData N p) (K : Type) [Field K] [Algebra ℚ_[p] K] [Algebra L K] : Prop :=
  ∀ r ∈ d.B, ∀ n : ℕ, 0 < n → ∃ z : ℤ_[p],
    scalar p K z = algebraMap L K ((fieldIncl N (d.f r)).coeff n)

theorem lift_of_positive [CharZero K] (d : TestData N p) (h : PositiveIntegral d K) :
    Extends p (genAJ d.A) := by
  rw [← d.start]
  apply finite_test (K := K) d.C d.f d.B d.gens
  intro r hr n
  by_cases hn : n = 0
  · subst n
    exact ⟨d.C.e r,constant_integral d r⟩
  exact h r hr n (Nat.pos_of_ne_zero hn)

def CoordinateInput : Prop :=
  ∀ (N p : ℕ) [Fact N.Prime] [Fact p.Prime],
    N = 11 ∨ 17 ≤ N → 2 < p →
    ∃ (d : TestData N p) (_ : Algebra L (AlgebraicClosure ℚ_[p])),
      PositiveIntegral d (AlgebraicClosure ℚ_[p])

theorem from_coefficients (h : CoordinateInput) : Frozen := by
  apply from_model_extension
  intro N p _ _ hn ho
  obtain ⟨d,_,ht⟩ := h N p hn ho
  exact ⟨d.A,lift_of_positive d ht⟩

end Fibre
end CuspDisk.Generic
