import MazurOdd.FinalCriterion
import Theorems.Thm_AlgebraicCurve_Place_evalAt_smul_smul_eq_baseAut_evalAt
/-! Descent of every affine test function to rational coefficients. -/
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


theorem Pin.unique {y z : Y J} (h : Pin y) (k : Pin z) : y = z := by
  apply point_inj J (inclusion N).toRingHom (inclusion N).injective
  apply generic_eq
  exact Eventually.of_forall fun v => ⟨_,h.sp v v _ (.base v),k.sp v v _ (.base v)⟩

theorem aj_act (σ : L ≃ₐ[ℚ] L) (w : Pt N) :
    σ • aj w = aj (arithmeticGalois (modularFunctionFieldFull N) σ • w) := by
  rw [galois_smul_pic0_def,aj,aj,difference,difference,SemilinearAut.pic0_smul_mk]
  apply congrArg Pic0.mk
  apply Subtype.ext
  rw [SemilinearAut.coe_degZeroSMulHom]
  change arithmeticGalois (modularFunctionFieldFull N) σ • placeDiff N w (cuspInftyBar N) =
    placeDiff N _ _
  rw [placeDiff,placeDiff,smul_sub,SemilinearAut.smul_single,SemilinearAut.smul_single,
    arithmeticGalois_smul_cuspInftyBar]

theorem Pin.galois {y : Y J} (hy : Pin y) (σ : L ≃ₐ[ℚ] L) :
    move (arithmeticRingAut (modularFunctionFieldFull N) σ).toRingHom y = y := by
  apply Pin.unique _ hy
  let g := arithmeticGalois (modularFunctionFieldFull N) σ
  let i := (arithmeticRingAut (modularFunctionFieldFull N) σ).toRingHom
  intro w
  obtain ⟨v,rfl⟩ := (MulAction.bijective g).surjective w
  obtain ⟨x,hx,hk⟩ := hy v
  have hm (r : v.toValuationSubring) : i r ∈ (g • v).toValuationSubring := by
    by_cases hr : (r : M N) = 0
    · rw [hr,map_zero]; exact zero_mem _
    apply ((g • v).mem_iff_ord_nonneg (show i r ≠ 0 from (map_ne_zero i).mpr hr)).mpr
    change 0 ≤ (g • v).ord (g • (r : M N))
    rw [SemilinearAut.ord_smul]
    exact (v.mem_iff_ord_nonneg hr).mp r.2
  let u := (i.comp v.toValuationSubring.subtype).codRestrict (g • v).toValuationSubring hm
  refine ⟨move u x,?_,?_⟩
  · rw [← hx,← move_comp,← move_comp]
    rfl
  · have eq : (residue (g • v) (degree_one _)).comp u =
        (σ : L →+* L).comp (residue v (degree_one _)) := by
      ext1 r
      rw [RingHom.comp_apply,RingHom.comp_apply,residue_eq,residue_eq]
      exact Place.evalAt_smul_smul_eq_baseAut_evalAt g v
        (v.isRational_iff_deg_eq_one.mpr (degree_one v))
        ((g • v).isRational_iff_deg_eq_one.mpr (degree_one _)) r
    rw [← move_comp,eq,move_comp,hk,← aj_act]
    exact RelativeGroupLaw.AlgPoints.ext (Subtype.ext (J.pts_galois σ (aj v)).symm)

theorem rational_coeff (d : TestData N p) (r : d.C.R) (n : ℤ) :
    ∃ a : ℚ, algebraMap ℚ L a = (fieldIncl N (d.f r)).coeff n := by
  have : IsGalois ℚ L := by
    have e : (AlgebraicClosure.instAlgebra ℚ : Algebra ℚ L) = (inferInstance : Algebra ℚ L) :=
      Subsingleton.elim _ _
    have g := @IsAlgClosure.isGalois ℚ L _ _ (AlgebraicClosure.instAlgebra ℚ) inferInstance _
    rw [e] at g
    exact g
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) _).mpr
  intro σ
  have h := (pinned d.A).galois σ
  rw [← d.start,move_pt] at h
  have e := DFunLike.congr_fun (Points.inj d.C.j h) r
  have hq : coeffMap (σ : L →+* L) (fieldIncl N (d.f r)) = fieldIncl N (d.f r) :=
    congrArg (fieldIncl N) e
  have hh := congrArg (fun x : LaurentSeries L => x.coeff n) hq
  exact (coeffMap_coeff (σ : L →+* L) (fieldIncl N (d.f r)) n).symm.trans hh

end Fibre
end CuspDisk.Generic
