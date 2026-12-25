import MazurOdd.ActualPoleCore
import Theorems.Thm_WeierstrassCurve_veluQuotient_oddOrderSummingSet_discriminant_ne_zero_of_addOrderOf_eq
import Theorems.Thm_ModularCurve_ModularPolynomialData_isRoot_map_j_veluQuotient_j_of_addOrderOf_eq_of_isAlgClosed
import Theorems.Thm_ModularCurve_exists_modularPolynomialData_evalSymm
import Theorems.Thm_ModularCurve_exists_place_of_modularPolynomial_eval_eq_zero
import Theorems.Thm_ModularCurve_place_eq_of_modularPolynomial_rootMultiplicity_eq_one

/-! Instantiation using the original five theorems from the FLT repository. -/
namespace StablePlace
open AlgebraicCurve ModularCurve WeierstrassCurve Affine
open scoped Classical
noncomputable section

theorem smooth_velu_native : SmoothVelu := by
  intro W hW n Q hQ
  exact WeierstrassCurve.veluQuotient_oddOrderSummingSet_discriminant_ne_zero_of_addOrderOf_eq
    W n Q hQ

theorem root_velu_native : RootVelu := by
  intro W hW n Q hQ hΔ data
  exact ModularCurve.ModularPolynomialData.isRoot_map_j_veluQuotient_j_of_addOrderOf_eq_of_isAlgClosed
    W n Q hQ hΔ data

theorem symmetric_data_native : SymmetricData := by
  intro p hp
  exact ModularCurve.exists_modularPolynomialData_evalSymm p

theorem lift_root_native : LiftRoot :=
  ModularCurve.exists_place_of_modularPolynomial_eval_eq_zero

theorem unique_lift_native : UniqueLift :=
  ModularCurve.place_eq_of_modularPolynomial_rootMultiplicity_eq_one

theorem actual_root
    (p : ℕ) [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2) (data : ModularPolynomialData p)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (Q : (E.toAffine.baseChange L).Point)
    (ho : addOrderOf Q = p) :
    AtRoot data (algebraMap ℚ L E.j) (quotientJ E Q) :=
  actual_root_of smooth_velu_native root_velu_native p hp hp2 data E Q ho

theorem actual_pole
    (p : ℕ) [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (Q : (E.toAffine.baseChange L).Point)
    (ho : addOrderOf Q = p)
    (hs : ∀ σ : L ≃ₐ[ℚ] L, ∃ k : ℕ, Point.map (W' := E.toAffine) σ.toAlgHom Q = k • Q)
    (ℓ : ℕ) (hl : ℓ.Prime) (hd : ℓ ∣ E.j.den) :
    ∃ (A : ValuationSubring L) (a b : L) (x : Pt p), A.LiesOverPrime ℓ ∧
      ((a = algebraMap ℚ L E.j ∧ b = quotientJ E Q) ∨
       (a = quotientJ E Q ∧ b = algebraMap ℚ L E.j)) ∧
      1 < A.valuation a ∧ A.valuation b = A.valuation a ^ p ∧ x.deg = 1 ∧
      (∀ σ : L ≃ₐ[ℚ] L, arithmeticGalois (modularFunctionFieldFull p) σ • x = x) ∧
      Over x a b :=
  actual_pole_of smooth_velu_native root_velu_native symmetric_data_native
    lift_root_native unique_lift_native p hp hp2 E Q ho hs ℓ hl hd

end
end StablePlace
