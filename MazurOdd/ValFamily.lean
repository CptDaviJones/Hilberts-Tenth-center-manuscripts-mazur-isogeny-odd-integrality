import MazurOdd.TraceFromPoints
import Theorems.Thm_AlgebraicCurve_Place_exists_toValuationSubring_eq_comap_ringHom
import Theorems.Thm_ModularCurve_hasPrincipalDivisors_modularFunctionFieldBar_unconditional
import Theorems.Thm_ModularCurve_isCurveOver_modularFunctionFieldBar
import Theorems.Thm_AlgebraicCurve_Place_deg_eq_one_of_isAlgClosed
import Theorems.Thm_ModularCurve_infinite_place_modularFunctionFieldBar
import Theorems.Thm_ModularCurve_finiteAlong_heckeAlphaBar_of_prime
import Theorems.Thm_ModularCurve_heckeInputsAlong_of_prime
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

theorem lift_val {F K : Type} [Field F] [Field K] (i : F →+* K) (B : ValuationSubring F) :
    ∃ A : ValuationSubring K, A.comap i = B := by
  let f := i.comp B.subtype
  obtain ⟨A,h,hf⟩ := IsLocalRing.exists_factor_valuationRing f
  refine ⟨A,ValuationSubring.ext _ _ ?_⟩
  intro x
  rw [ValuationSubring.mem_comap]
  refine ⟨fun hx => ?_,fun hx => h ⟨x,hx⟩⟩
  by_cases hx0 : x = 0
  · rw [hx0]; exact zero_mem _
  rcases B.mem_or_inv_mem x with h'|h'
  · exact h'
  let u : B := ⟨x⁻¹,h'⟩
  have ht : IsUnit ((f.codRestrict A.toSubring h) u) := by
    apply IsUnit.of_mul_eq_one (⟨i x,hx⟩ : A.toSubring)
    apply Subtype.ext
    change i x⁻¹ * i x = 1
    rw [← map_mul,inv_mul_cancel₀ hx0,map_one]
  obtain ⟨a,ha⟩ := (hf.map_nonunit u ht).exists_right_inv
  have he : x⁻¹ * (a : F) = 1 := congrArg B.subtype ha
  have he' : (a : F) = x := by
    apply mul_left_cancel₀ (inv_ne_zero hx0)
    rw [he,inv_mul_cancel₀ hx0]
  rw [← he']
  exact a.2

def V (v : Pt N) : ValuationSubring (Closure N) :=
  (lift_val (inclusion N).toRingHom v.toValuationSubring).choose

theorem V_spec (v : Pt N) : (V v).comap (inclusion N).toRingHom = v.toValuationSubring :=
  (lift_val (inclusion N).toRingHom v.toValuationSubring).choose_spec

theorem ev_base (x : M N) : ∀ᶠ v : Pt N in cofinite, inclusion N x ∈ V v := by
  by_cases hz : x = 0
  · rw [hz,map_zero]
    exact Eventually.of_forall fun _ => zero_mem _
  let : HasPrincipalDivisors L (M N) := hasPrincipalDivisors_modularFunctionFieldBar_unconditional N
  obtain ⟨D,hD,_⟩ := HasPrincipalDivisors.exists_divisor (K := L) x hz
  have he : ∀ᶠ v in cofinite, v ∉ D.support := D.support.finite_toSet.compl_mem_cofinite
  filter_upwards [he] with v hv
  change (inclusion N).toRingHom x ∈ V v
  rw [← ValuationSubring.mem_comap,V_spec,v.mem_iff_ord_nonneg hz,← hD]
  exact le_of_eq (Finsupp.notMem_support_iff.mp hv).symm

theorem ev_any (x : Closure N) : ∀ᶠ v : Pt N in cofinite, x ∈ V v := by
  obtain ⟨P,hP,hx⟩ := (show IsAlgebraic (M N) x from Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let f := inclusion N
  have he : ∀ᶠ v : Pt N in cofinite, ∀ n ∈ P.support, f (P.coeff n) ∈ V v :=
    (eventually_all_finset _).mpr fun n _ => ev_base _
  filter_upwards [he] with v hv
  let A := V v
  have hl : P.map f.toRingHom ∈ Polynomial.lifts A.subtype := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    refine ⟨⟨_,?_⟩,rfl⟩
    by_cases hn : n ∈ P.support
    · exact hv n hn
    · rw [Polynomial.notMem_support_iff.mp hn,map_zero]
      exact zero_mem _
  obtain ⟨Q,hQ,_,hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl (hP.map _)
  have hi : IsIntegral A x := by
    refine ⟨Q,hm,?_⟩
    change Polynomial.eval₂ A.subtype x Q = 0
    rw [Polynomial.eval₂_eq_eval_map,hQ,Polynomial.eval_map]
    exact hx
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  rw [← ha]
  exact a.2

abbrev κ (v : Pt N) := IsLocalRing.ResidueField ↥(V v)
def red (v : Pt N) : ↥(V v) →+* κ v := IsLocalRing.residue _

theorem ev_unit (x : Closure N) (hx : x ≠ 0) :
    ∀ᶠ v : Pt N in cofinite, ∀ a : V v, (a : Closure N) = x → red v a ≠ 0 := by
  filter_upwards [ev_any x⁻¹] with v hv a ha
  have hu : a * (⟨x⁻¹,hv⟩ : V v) = 1 := Subtype.ext (show (a : Closure N) * x⁻¹ = 1 by
    rw [ha,mul_inv_cancel₀ hx])
  exact (IsUnit.of_mul_eq_one _ hu).map (red v) |>.ne_zero

end Fibre
end CuspDisk.Generic
