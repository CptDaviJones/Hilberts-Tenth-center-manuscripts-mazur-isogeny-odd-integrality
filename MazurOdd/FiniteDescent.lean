import Definitions.Def_ModularCurve_MazurStepThreeInputs
import Definitions.Def_ModularCurve_HeckeModule
import Definitions.Def_ModularCurve_EisensteinIdeal

/-! Arithmetic descent from the point-group Eisenstein quotient.

The starting point is the FLT definition of rationality modulo the kernel.
No action of Galois on the quotient needs to be constructed. A single
positive exponent works for all rational quotient classes. A lift to J
preserves the exponent and has Eisenstein evaluation exactly one.
-/

namespace MazurDescent
open ModularCurve AlgebraicCurve
noncomputable section

variable (N : ℕ) [NeZero N] (M : Module HeckeAlg (JZero N))

/-- The additive group structure on the FLT rational set follows by taking
the image of its full preimage. This does not assume rational lifts. -/
def rationalGroup : AddSubgroup (EisensteinQuotient N M) :=
  letI := M
  let K := eisensteinKernelSubmodule N M
  let H : AddSubgroup (JZero N) := {
    carrier := {x | ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, σ • x - x ∈ K}
    zero_mem' := by
      intro σ
      rw [smul_zero, sub_self]
      exact K.zero_mem
    add_mem' := by
      intro x y hx hy σ
      rw [smul_add, add_sub_add_comm]
      exact K.add_mem (hx σ) (hy σ)
    neg_mem' := by
      intro x hx σ
      rw [smul_neg, neg_sub_neg, ← neg_sub]
      exact K.neg_mem (hx σ) }
  H.map (eisensteinQuotientMk N M)

omit [NeZero N] in
theorem rationalGroup_carrier :
    (rationalGroup N M : Set _) = eisensteinQuotientRational N M := rfl

/-- Finiteness gives the same positive annihilator for every rational
class. The exponent is the actual cardinality of the FLT rational set. -/
theorem finite_exponent (hf : EisensteinQuotientInvariantsFiniteAt N M) :
    0 < Nat.card ↥(eisensteinQuotientRational N M) ∧
    ∀ z ∈ eisensteinQuotientRational N M,
      Nat.card ↥(eisensteinQuotientRational N M) • z = 0 := by
  let H := rationalGroup N M
  have hs := (eisensteinQuotientInvariantsFiniteAt_iff N M).mp hf
  let : Finite ↥H := hs.to_subtype
  change 0 < Nat.card ↥H ∧ ∀ z ∈ H, Nat.card ↥H • z = 0
  refine ⟨Nat.card_pos, ?_⟩
  intro z hz
  let y : H := ⟨z,hz⟩
  have hy : Nat.card ↥H • y = 0 :=
    (addOrderOf_dvd_iff_nsmul_eq_zero (x := y)).mp (addOrderOf_dvd_natCard y)
  exact congrArg H.subtype hy |>.trans (map_zero H.subtype)

theorem fixed_torsion (hf : EisensteinQuotientInvariantsFiniteAt N M) (D : JZero N)
    (hD : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, σ • D = D) :
    IsOfFinAddOrder (eisensteinQuotientMk N M D) := by
  obtain ⟨hm,h⟩ := finite_exponent N M hf
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨_,hm,h _ ⟨D,fun σ => by rw [hD σ,sub_self]; exact Submodule.zero_mem _,rfl⟩⟩

omit [NeZero N] in
/-- Clear all kernel terms simultaneously by multiplication in 1+I. -/
theorem clear_normalized {J : Type*} [AddCommGroup J] [Module HeckeAlg J] (y : J)
    (hy : y ∈ eisensteinKernel J (eisensteinIdeal N) • (⊤ : Submodule HeckeAlg J)) :
    ∃ t : HeckeAlg, eisensteinEval N t = 1 ∧ t • y = 0 := by
  refine Submodule.smul_induction_on
    (p := fun z => ∃ t : HeckeAlg, eisensteinEval N t = 1 ∧ t • z = 0) hy ?_ ?_
  · rintro a ⟨i,hi,h⟩ x _
    have hi0 : eisensteinEval N i = 0 := (mem_eigenIdeal_iff _ _).mp hi
    exact ⟨1+i, by rw [map_add, map_one, hi0, add_zero], by rw [← mul_smul,h x]⟩
  · rintro x y ⟨s,hs,hx⟩ ⟨t,ht,hy⟩
    refine ⟨s*t, by rw [map_mul,hs,ht,mul_one], ?_⟩
    rw [smul_add,mul_smul,smul_comm s t x,hx,smul_zero,mul_smul,hy,smul_zero,zero_add]

omit [NeZero N] in
theorem lift_exponent (D : JZero N) (m : ℕ)
    (h : m • eisensteinQuotientMk N M D = 0) :
    letI := M
    ∃ t : HeckeAlg, eisensteinEval N t = 1 ∧ m • (t • D) = 0 := by
  let := M
  have hmk : (eisensteinKernelSubmodule N M).mkQ (m • D) = 0 := by
    rw [map_nsmul]
    exact h
  obtain ⟨t,ht,hkill⟩ := clear_normalized N (m • D) ((Submodule.Quotient.mk_eq_zero _).mp hmk)
  exact ⟨t,ht, by rw [smul_comm m t,hkill]⟩

/-- If a normalized operator is zero, 1 belongs to the Eisenstein
kernel and the point-group quotient is trivial. -/
theorem normalized_nonzero (hc : HeckeOperatorsCommuteBar N)
    (hne : ∃ x : JZero N, x ∉ eisensteinKernelSubmodule N (heckeModuleBar N))
    {t : HeckeAlg} (ht : eisensteinEval N t = 1) :
    heckeEvalBar hc t ≠ 0 := by
  let := heckeModuleBar N
  rintro h
  obtain ⟨x,hx⟩ := hne
  have hi : t-1 ∈ eisensteinIdeal N := by
    apply (mem_eigenIdeal_iff _ _).mpr
    change eisensteinEval N (t-1) = 0
    rw [map_sub,map_one,ht,sub_self]
  have hk : (1 : HeckeAlg) ∈ eisensteinKernel (JZero N) (eisensteinIdeal N) := by
    refine ⟨t-1,hi,fun y => ?_⟩
    rw [add_comm,sub_add_cancel,mul_one,heckeModuleBar_smul_def hc,h,LinearMap.zero_apply]
  apply hx
  have hmem : (1 : HeckeAlg) • x ∈ eisensteinKernelSubmodule N (heckeModuleBar N) :=
    Submodule.smul_mem_smul hk (Submodule.mem_top)
  rwa [one_smul] at hmem

/-- No auxiliary prime is required. Only the finite-order assertion on
this individual class and nontriviality of the quotient are used. -/
theorem operator_of_torsion (hc : HeckeOperatorsCommuteBar N)
    (hne : ∃ x : JZero N, x ∉ eisensteinKernelSubmodule N (heckeModuleBar N))
    (D : JZero N) (hd : IsOfFinAddOrder (eisensteinQuotientMk N (heckeModuleBar N) D)) :
    ∃ t : HeckeAlg, eisensteinEval N t = 1 ∧ heckeEvalBar hc t ≠ 0 ∧
      IsOfFinAddOrder (heckeEvalBar hc t D) := by
  let := heckeModuleBar N
  obtain ⟨m,hm,h⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hd
  obtain ⟨t,ht,hz⟩ := lift_exponent N (heckeModuleBar N) D m h
  rw [heckeModuleBar_smul_def hc] at hz
  exact ⟨t,ht,normalized_nonzero N hc hne ht,
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m,hm,hz⟩⟩

theorem finite_descent (hc : HeckeOperatorsCommuteBar N)
    (hf : EisensteinQuotientInvariantsFiniteAt N (heckeModuleBar N))
    (hs : CuspidalClassSurvives N (heckeModuleBar N))
    (D : JZero N) (hD : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, σ • D = D) :
    ∃ t : HeckeAlg, eisensteinEval N t = 1 ∧ heckeEvalBar hc t ≠ 0 ∧
      IsOfFinAddOrder (heckeEvalBar hc t D) :=
  operator_of_torsion N hc ⟨cuspidalClass N,hs⟩ D
    (fixed_torsion N (heckeModuleBar N) hf D hD)

/-- A second criterion uses the action on a nonzero cuspidal class.
It also records the exact action of the witness on that class. -/
theorem fixes_cusp_descent (hc : HeckeOperatorsCommuteBar N)
    (hf : EisensteinQuotientInvariantsFiniteAt N (heckeModuleBar N))
    (hC : cuspidalClass N ≠ 0)
    (D : JZero N) (hD : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, σ • D = D) :
    letI := heckeModuleBar N
    (∀ i ∈ eisensteinIdeal N, i • cuspidalClass N = 0) →
    ∃ t : HeckeAlg, eisensteinEval N t = 1 ∧ heckeEvalBar hc t ≠ 0 ∧
      heckeEvalBar hc t (cuspidalClass N) = cuspidalClass N ∧
      IsOfFinAddOrder (heckeEvalBar hc t D) := by
  let := heckeModuleBar N
  intro hi
  obtain ⟨m,hm,h⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
    (fixed_torsion N (heckeModuleBar N) hf D hD)
  obtain ⟨t,ht,hz⟩ := lift_exponent N (heckeModuleBar N) D m h
  have hi' : t-1 ∈ eisensteinIdeal N := by
    apply (mem_eigenIdeal_iff _ _).mpr
    change eisensteinEval N (t-1) = 0
    rw [map_sub,map_one,ht,sub_self]
  have hfix := hi _ hi'
  rw [sub_smul,one_smul,sub_eq_zero,heckeModuleBar_smul_def hc] at hfix
  rw [heckeModuleBar_smul_def hc] at hz
  refine ⟨t,ht,?_,hfix,isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m,hm,hz⟩⟩
  intro hzero
  rw [hzero,LinearMap.zero_apply] at hfix
  exact hC hfix.symm

end
end MazurDescent
