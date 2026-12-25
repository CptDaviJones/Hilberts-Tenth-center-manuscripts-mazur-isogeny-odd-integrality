import MazurOdd.FiniteChart
/-! An arbitrary embedding of the constants can be used to test
integrality. This comparison does not assume the existence of an
integral Abel--Jacobi arc. -/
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

variable [Algebra ℚ_[p] K] [CharZero K] [Algebra L K]

local instance world_char (p : ℕ) [Fact p.Prime] : CharZero (World p) :=
  by
    have hi : Function.Injective ((incP p).comp (PowerSeries.C (R := ℤ_[p]))) :=
      (incP_inj p).comp PowerSeries.C_injective
    exact (RingHom.charZero_iff hi).mp inferInstance

def composeField (p : ℕ) [Fact p.Prime] (N : ℕ) [Fact N.Prime] (c : L →+* World p) :
    M N →+* World p :=
  (Algebra.TensorProduct.productMap c.toRatAlgHom
    ((fromFr p).comp (ratio N)).toRatAlgHom).toRingHom.comp
      (baseChangeEquiv L (modularFunctionFieldFull N)).symm.toRingEquiv.toRingHom

theorem compose_base (c : L →+* World p) : Compatible (composeField p N c) := by
  intro f
  change Algebra.TensorProduct.productMap c.toRatAlgHom ((fromFr p).comp (ratio N)).toRatAlgHom
    ((baseChangeEquiv L (modularFunctionFieldFull N)).symm (realize f)) = _
  rw [Infinity.realize,baseChangeEquiv_symm_coeffEmb,Algebra.TensorProduct.productMap_apply_tmul,map_one,one_mul]
  rfl

theorem compose_const (c : L →+* World p) (a : L) :
    composeField p N c (algebraMap L (M N) a) = c a := by
  change Algebra.TensorProduct.productMap c.toRatAlgHom ((fromFr p).comp (ratio N)).toRatAlgHom
    ((baseChangeEquiv L (modularFunctionFieldFull N)).symm (algebraMap L (M N) a)) = _
  rw [AlgEquiv.commutes]
  change Algebra.TensorProduct.productMap c.toRatAlgHom ((fromFr p).comp (ratio N)).toRatAlgHom
    (a ⊗ₜ[ℚ] (1 : F N)) = _
  rw [Algebra.TensorProduct.productMap_apply_tmul,map_one,mul_one]
  rfl

theorem world_realization (K : Type) [Field K] [CharZero K] [Algebra ℚ_[p] K] [Algebra L K]
    (N : ℕ) [Fact N.Prime] :
    let a := algebraMap (LaurentSeries K) (AlgebraicClosure (LaurentSeries K))
    ∃ (j : World p →+* AlgebraicClosure (LaurentSeries K)) (g : M N →+* World p),
      Compatible g ∧ j.comp (incP p) = a.comp (ιP K p) ∧ j.comp g = a.comp (ιM K N) := by
  let R := AlgebraicClosure (LaurentSeries K)
  let a := algebraMap (LaurentSeries K) R
  let hq : ‖(0 : ℤ_[p])‖ < 1 := by simp
  have : CharZero R := (RingHom.charZero_iff (a.comp (HahnSeries.C (Γ := ℤ) (R := K))).injective).mp inferInstance
  obtain ⟨j,hj⟩ := formal_lift (a.comp (sh K hq)) (a.injective.comp (sh_inj K hq))
  obtain ⟨c,hc⟩ := normal_constants j
    (a.comp ((HahnSeries.C (Γ := ℤ)).comp (algebraMap L K)))
  let g := composeField p N c
  have hg : Compatible g := compose_base _
  refine ⟨j,g,hg,?_,?_⟩
  · rw [hj,sh,translate_zero]
    rfl
  · have hf : j.comp (fromFr p) =
        a.comp (IsFractionRing.lift (K := Fr) (local_inj K hq)) := by
      apply IsFractionRing.ringHom_ext (A := S)
      intro x
      rw [RingHom.comp_apply,RingHom.comp_apply,fromFr,
        IsFractionRing.lift_algebraMap,IsFractionRing.lift_algebraMap]
      exact DFunLike.congr_fun hj (toS p x)
    rw [← at_origin K N hq]
    apply M_ext
    · intro t
      rw [RingHom.comp_apply,RingHom.comp_apply,center_const]
      unfold g
      rw [compose_const]
      exact DFunLike.congr_fun hc t
    · intro f
      rw [RingHom.comp_apply,RingHom.comp_apply,hg,center_base]
      exact DFunLike.congr_fun hf (ratio N f)

def IntegralAt (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra ℚ_[p] K] [Algebra L K]
    (f : O N) : Prop :=
  ∀ n : ℕ, ∃ z : ℤ_[p], scalar p K z = algebraMap L K ((fieldIncl N f).coeff n)

omit [CharZero K] in
theorem at_iff (f : O N) :
    IntegralAt p K f ↔ ∃ z : PS p, ιP K p z = ιM K N f := by
  constructor
  · intro h
    choose z hz using h
    refine ⟨PowerSeries.mk z,?_⟩
    ext n
    by_cases hn : n < 0
    · have h0 : 0 ≤ (fieldIncl N f).order := by
        by_cases he : (f : M N) = 0
        · rw [he,map_zero]; simp
        have hv := ((cuspInftyBar N).mem_iff_ord_nonneg he).mp f.2
        rw [ord_cuspInftyBar] at hv
        exact hv
      rw [ιP,RingHom.comp_apply,ls,ofPowerSeries_coeff_of_neg _ hn,ιM,
        RingHom.comp_apply,laurentMap_coeff,HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hn h0),
        map_zero]
    · obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hn)
      rw [inclP_coeff,PowerSeries.coeff_mk,ιM,RingHom.comp_apply,laurentMap_coeff,hz]
  · rintro ⟨z,hz⟩ n
    refine ⟨PowerSeries.coeff n z,?_⟩
    rw [← inclP_coeff,hz,ιM,RingHom.comp_apply,laurentMap_coeff]

theorem finite_test (C : Chart J.comm p) (f : C.R →+* ↥(O N))
    (B : Finset C.R) (hB : Algebra.adjoin ℤ (B : Set C.R) = ⊤)
    (h : ∀ r ∈ B, IntegralAt p K (f r)) :
    Extends p (pt C.j J.comm ((O N).subtype.comp f)) := by
  obtain ⟨j,g,hg,he,he'⟩ := world_realization (p := p) K N
  refine extend_finite C f B hB g hg ?_
  intro r hr
  obtain ⟨a,ha⟩ := (at_iff _).mp (h r hr)
  refine ⟨a,j.injective ?_⟩
  exact (DFunLike.congr_fun he a).trans ((congrArg
    (algebraMap (LaurentSeries K) (AlgebraicClosure (LaurentSeries K))) ha).trans
      (DFunLike.congr_fun he' (f r : M N)).symm)

end Fibre
end CuspDisk.Generic
