import MazurOdd.MoveArc
import MazurOdd.ReduceAt
/-! Specialize the generic lift to both endpoints. -/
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

open PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology
local instance : IsLinearTopology ℤ_[p] ℤ_[p] := linear_padic
variable [Algebra ℚ_[p] K] [CharZero K] [Algebra L K]

theorem translate_zero (h : ‖(0 : ℤ_[p])‖ < 1) :
    translate h = AlgHom.id ℤ_[p] (PS p) := by
  have hc : Continuous (translate h) := continuous_aeval _
  have hi : Continuous (AlgHom.id ℤ_[p] (PS p)) := continuous_id
  rw [← aeval_unique hc,← aeval_unique hi]
  congr 1
  change translate h X = X
  rw [translate_X,map_zero,zero_add]

theorem at_origin (K : Type) [Field K] [CharZero K] [Algebra ℚ_[p] K] [Algebra L K]
    (N : ℕ) [Fact N.Prime] (h : ‖(0 : ℤ_[p])‖ < 1) :
    center K N h = ιM K N := by
  apply M_ext
  · intro c
    rw [center_const]
    change HahnSeries.C _ = laurentMap (algebraMap L K) (algebraMap L (LaurentSeries L) c)
    rw [algebraMap_laurentSeries_eq_single]
    ext n
    rw [laurentMap_coeff,HahnSeries.C_apply,HahnSeries.coeff_single,HahnSeries.coeff_single]
    split <;> simp
  · intro f
    rw [center_base]
    have he : (IsFractionRing.lift (K := Fr) (local_inj K h)) =
        (laurentMap (algebraMap L K)).comp ((coeffEmb L).comp embedFr) := by
      apply IsFractionRing.ringHom_ext (A := S)
      intro a
      rw [IsFractionRing.lift_algebraMap,RingHom.comp_apply,RingHom.comp_apply,embed_map]
      change ls K (PowerSeries.map (scalar p K) (translate h (toS p a))) =
        laurentMap (algebraMap L K) (coeffEmb L (asQ a))
      rw [translate_zero,AlgHom.id_apply,emb_int,laurentMap_ofPowerSeries,ls]
      congr 1
      ext n
      simp only [toS,coeff_map,Int.coe_castRingHom,map_intCast]
    rw [rationalLS,RingHom.comp_apply,he,RingHom.comp_apply,RingHom.comp_apply,ratio_spec]
    rfl

theorem cusp_eval (f : M N) (hf : f ∈ (cuspInftyBar N).toValuationSubring) :
    (cuspInftyBar N).evalAt f = (fieldIncl N f).coeff 0 := by
  let v := cuspInftyBar N
  let c := v.evalAt f
  have he : (fieldIncl N (algebraMap L (M N) c)).coeff 0 = c := by
    change (algebraMap L (LaurentSeries L) c).coeff 0 = _
    rw [algebraMap_laurentSeries_eq_single,HahnSeries.coeff_single,if_pos rfl]
  by_cases h : f = algebraMap L (M N) c
  · exact he.symm.trans (congrArg (fun x => (fieldIncl N x).coeff 0) h.symm)
  have hh := (v.mem_and_evalAt_eq_iff_ord_sub_algebraMap_pos
    (v.isRational_iff_deg_eq_one.mpr (degree_one _)) f c h).mp ⟨hf,rfl⟩
  rw [show v = cuspInftyBar N from rfl,ord_cuspInftyBar] at hh
  have hz : (fieldIncl N (f - algebraMap L (M N) c)).coeff 0 = 0 :=
    HahnSeries.coeff_eq_zero_of_lt_order hh
  rw [map_sub,HahnSeries.coeff_sub,he,sub_eq_zero] at hz
  exact hz.symm

omit [CharZero K] in
theorem origin_from_generic (x : Pts J.comm (PS p)) (y : Y J)
    (hy : Pin y) (h : Agrees K x y) :
    move (PowerSeries.constantCoeff (R := ℤ_[p])) x = 0 := by
  have hr (f : M N) (hf : f ∈ (cuspInftyBar N).toValuationSubring) :
      0 ≤ (ιM K N f).order := by
    have hh : 0 ≤ (fieldIncl N f).order := by
      by_cases hz : f = 0
      · rw [hz,map_zero]; simp
      have hv := ((cuspInftyBar N).mem_iff_ord_nonneg hz).mp hf
      rw [ord_cuspInftyBar] at hv
      exact hv
    obtain ⟨a,ha⟩ := power_lift _ hh
    rw [ιM,RingHom.comp_apply,← ha,ls,laurentMap_ofPowerSeries]
    exact ord_nonneg _
  have he (f : M N) (hf : f ∈ (cuspInftyBar N).toValuationSubring) :
      algebraMap L K ((cuspInftyBar N).evalAt f) = (ιM K N f).coeff 0 := by
    rw [cusp_eval f hf,ιM,RingHom.comp_apply,laurentMap_coeff]
  have H := reduce_at x y hy (cuspInftyBar N) (PowerSeries.map (scalar p K))
    (ιM K N) (algebraMap L K) h hr he
  have hc : PowerSeries.constantCoeff.comp (PowerSeries.map (scalar p K)) =
      (scalar p K).comp (PowerSeries.constantCoeff (R := ℤ_[p])) := by
    ext1 f
    rw [RingHom.comp_apply,RingHom.comp_apply,← coeff_zero_eq_constantCoeff,coeff_map,
      coeff_zero_eq_constantCoeff]
  have hz : aj (cuspInftyBar N) = 0 := by
    rw [← project_single]
    change Pic0.mk _ = _
    rw [← Pic0.mk_zero]
    apply congrArg Pic0.mk
    apply Subtype.ext
    change Finsupp.single (cuspInftyBar N) (1 : ℤ) - Divisor.degree (Finsupp.single (cuspInftyBar N) 1) •
      Finsupp.single (cuspInftyBar N) 1 = 0
    simp [Divisor.degree_single,deg_cuspInftyBar]
  rw [hc,move_comp,hz,map_zero,map_zero] at H
  exact point_inj J (scalar p K) (scalar_inj _ _) (H.trans (map_zero _).symm)

end Fibre
end CuspDisk.Generic
