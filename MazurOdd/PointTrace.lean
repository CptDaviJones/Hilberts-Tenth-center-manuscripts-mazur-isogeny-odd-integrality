import MazurOdd.FieldForm
import Theorems.Thm_AlgebraicCurve_Differential_pullbackAlong_traceAlong_eq_sum_lifts
import Theorems.Thm_ModularCurve_finiteAlong_heckeBetaBar_of_prime
import Theorems.Thm_AlgebraicCurve_separableAlong_of_charZero
noncomputable section
namespace CuspDisk.Generic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open ModularCurve AlgebraicCurve StablePlace CuspDisk.Infinity CuspDisk.Shrink
open CuspDisk.Points CuspDisk.Neron PowerSeries TrivSqZeroExt
open scoped KaehlerDifferential Classical
variable {N p : ℕ} [Fact N.Prime] [Fact p.Prime] {K : Type} [Field K]
variable [Algebra L K]
variable {J : JZeroNeronIdentityComponent N}

open AlgebraicCurve.Differential

open scoped TensorProduct

abbrev Closure (N : ℕ) [Fact N.Prime] := AlgebraicClosure (M N)
def inclusion (N : ℕ) [Fact N.Prime] : M N →ₐ[L] Closure N :=
  IsScalarTower.toAlgHom L (M N) (Closure N)

theorem pullback_inj (N : ℕ) [Fact N.Prime] :
    Function.Injective (pullbackAlong (inclusion N)) := by
  let : Algebra.FormallyEtale (M N) (Closure N) :=
    Algebra.FormallyEtale.of_isSeparable (M N) (Closure N)
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale L (M N) (Closure N)
  have he (ω : Omega N) : e ((1 : Closure N) ⊗ₜ[M N] ω) = pullbackAlong (inclusion N) ω := by
    unfold e
    rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
      KaehlerDifferential.mapBaseChange_tmul,one_smul]
    obtain ⟨c,rfl⟩ := diff_basis ω
    rw [pullbackAlong_smul,pullbackAlong_D,LinearMap.map_smul_of_tower,
      KaehlerDifferential.map_D]
    exact (IsScalarTower.algebraMap_smul (Closure N) c _).symm
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one (M N) (one_ne_zero : (1:Closure N) ≠ 0)
  intro x y h
  rw [← he,← he] at h
  have ht := congrArg (f.rTensor (Omega N)) (e.injective h)
  simpa only [LinearMap.rTensor_tmul,hf,TensorProduct.lid_tmul,one_smul] using
    congrArg (TensorProduct.lid (M N) (Omega N)) ht

omit [Algebra L K] in
theorem from_dual {V : Type} [AddCommGroup V] [Module K V] (x y : V)
    (h : ∀ f : Module.Dual K V, f x = f y) : x = y := by
  by_contra he
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K (sub_ne_zero.mpr he)
  rw [map_sub,h,sub_self] at hf
  exact zero_ne_one hf

variable {B : Type} [Field B] [Algebra L B]

omit [Fact N.Prime] in
theorem finite_sep (φ : M N →ₐ[L] B) (h : FiniteAlong L φ) : SeparableAlong L φ := by
  let := algebraAlong φ
  have : Module.Finite (M N) B := h
  show Algebra.IsSeparable (M N) B
  infer_instance

theorem pull_comp (a : M N →ₐ[L] B) (σ : B →ₐ[L] K) (ω : Omega N) :
    pullbackAlong (σ.comp a) ω = pullbackAlong σ (pullbackAlong a ω) := by
  obtain ⟨c,rfl⟩ := diff_basis ω
  rw [pullbackAlong_smul,pullbackAlong_D,pullbackAlong_smul,pullbackAlong_D,
    pullbackAlong_smul,pullbackAlong_D]
  rfl

/-- The trace identity for logarithmic derivatives follows from an
identity of points modulo an arbitrary constant over the base field. -/
theorem derivative_trace (a b : M N →ₐ[L] B) (hf : FiniteAlong L b)
    (S : Finset (B →ₐ[L] Closure N)) (hS : ∀ σ, σ ∈ S ↔ σ.comp b = inclusion N)
    (y z : Y J) (c : Pts J.comm L)
    (hz : move (inclusion N).toRingHom z =
      (∑ σ ∈ S, move (σ.comp a).toRingHom y) + move (algebraMap L (Closure N)) c)
    (s : Test J p) :
    covector s z = correspondence b a (covector s y) := by
  apply pullback_inj
  rw [correspondence_apply,pullbackAlong_traceAlong_eq_sum_lifts L _ _ _ b hf
    (finite_sep b hf) _ S hS]
  apply from_dual (K := Closure N)
  intro ℓ
  rw [← FieldForm.natural,hz,map_add,FieldForm.constant_zero,add_zero,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [FieldForm.natural,pull_comp]

end CuspDisk.Generic
