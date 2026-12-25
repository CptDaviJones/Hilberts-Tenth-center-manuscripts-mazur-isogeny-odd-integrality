import MazurOdd.GenericJet
import MazurOdd.DiskSections
/-! Naturality diagrams for the first variations, on rings. -/
noncomputable section
namespace CuspDisk.Generic
open ModularCurve AlgebraicCurve StablePlace CuspDisk.Infinity CuspDisk.Shrink
open PowerSeries TrivSqZeroExt
open scoped KaehlerDifferential Classical
variable {N : ℕ} [NeZero N] {p : ℕ} [Fact p.Prime]
variable {A B : Type} [CommRing A] [CommRing B]
variable {K : Type} [Field K]
variable [Algebra ℚ_[p] K] [Algebra L K]

def ιM (K : Type) [Field K] [Algebra L K] (N : ℕ) [NeZero N] : M N →+* LaurentSeries K :=
  (laurentMap (algebraMap L K)).comp (fieldIncl N)
def ιP (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] K] :
    PS p →+* LaurentSeries K :=
  (ls K).comp (PowerSeries.map (scalar p K))

def γ (N : ℕ) [NeZero N] (K : Type) [Field K] [Algebra L K] : LaurentSeries K :=
  laurentMap (algebraMap L K) (δ N)

theorem jetM :
    (twist (ιM K N) (γ N K)).comp (jetField N) = (jetLS K).comp (ιM K N) := by
  apply RingHom.ext
  intro f
  refine TrivSqZeroExt.ext rfl ?_
  change laurentMap (algebraMap L K) (fieldIncl N (speed f)) *
    laurentMap (algebraMap L K) (δ N) =
    thetaL K (laurentMap (algebraMap L K) (fieldIncl N f))
  rw [← map_mul,speed_eq]
  ext n
  rw [theta_coeff,laurentMap_coeff,laurentMap_coeff,theta_coeff,map_mul,map_intCast]

theorem jetP :
    (twist (ιP K p) 1).comp (jet (p := p)) = (jetLS K).comp (ιP K p) := by
  apply RingHom.ext
  intro f
  refine TrivSqZeroExt.ext rfl ?_
  change ιP K p (euler f) * 1 = thetaL K (ιP K p f)
  rw [mul_one,thetaL_apply,ιP,RingHom.comp_apply,RingHom.comp_apply,ls,
    deriv_of_PS,derivative_map,euler,map_mul,PowerSeries.map_X,map_mul,HahnSeries.ofPowerSeries_X]

def generic (N : ℕ) [NeZero N] : InfRing N →+* M N :=
  (baseChangeEquiv L (modularFunctionFieldFull N)).toRingEquiv.toRingHom.comp
    (Algebra.TensorProduct.includeRight.toRingHom.comp
      (TwoChartIntegralModel.chartAlgInf ℤ (F N) (IgusaScheme.jFull N)).val.toRingHom)

theorem generic_spec (r : InfRing N) : generic N r = realize (r : F N) :=
  baseChangeEquiv_one_tmul L (modularFunctionFieldFull N) (r : F N)

theorem generic_square :
    (ιP K p).comp (disk N p) = (ιM K N).comp (generic N) := by
  apply RingHom.ext
  intro r
  rw [RingHom.comp_apply,RingHom.comp_apply,generic_spec]
  change ls K (PowerSeries.map (scalar p K) (PowerSeries.map (Int.castRingHom ℤ_[p]) (chart N r))) =
    laurentMap (algebraMap L K) (coeffEmb L ((r : F N) : E))
  rw [← chart_spec,emb_int,laurentMap_ofPowerSeries,ls]
  congr 1
  ext n
  simp only [coeff_map,Int.coe_castRingHom,map_intCast]

theorem inclP_coeff (f : PS p) (n : ℕ) :
    (ιP K p f).coeff (n : ℤ) = scalar p K (coeff n f) := by
  rw [ιP,RingHom.comp_apply,ls,HahnSeries.ofPowerSeries_apply_coeff,coeff_map]

def form (c : M N) : Omega N := c • KaehlerDifferential.D L (M N) (jBar N)⁻¹

theorem form_diff (c : M N) :
    diffQExpBar N (form c) = fieldIncl N c * δ N := by
  have h := isQExpansionDiffAlong_qExpansionDiffAlong (modularFunctionFieldBar N).val
  rw [← qExpansionDiffAlong_val_eq_diffQExpBar,form,h.2,h.1]
  rfl

theorem form_coeff (c : M N) (n : ℕ) :
    algebraMap L K ((diffQExpBar N (form c)).coeff (n : ℤ)) =
    (ιM K N c * γ N K).coeff (n : ℤ) := by
  rw [form_diff,ιM,RingHom.comp_apply,γ,← map_mul,laurentMap_coeff]

end CuspDisk.Generic
