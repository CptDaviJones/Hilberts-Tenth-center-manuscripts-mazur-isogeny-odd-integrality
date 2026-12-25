import MazurOdd.CenterPoint
import MazurOdd.CenterOmega
import Theorems.Thm_ModularCurve_ord_cuspInftyBar
import Theorems.Thm_ModularCurve_deg_cuspInftyBar
import Theorems.Thm_AlgebraicCurve_Place_mem_and_evalAt_eq_iff_ord_sub_algebraMap_pos

/-! The two sections of the actual integral two-chart curve.
The endpoints are specified by evaluation at the two FLT places
on the entire normalization ring. -/
noncomputable section
namespace CuspDisk.Infinity
open PowerSeries ModularCurve AlgebraicCurve
open AlgebraicCurve.TwoChartIntegralModel
open scoped Classical
variable {N : ℕ} [NeZero N]
open CuspDisk.Shrink StablePlace MazurDescent
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {q : ℤ_[p]}
variable {K : Type} [Field K] [Algebra ℚ_[p] K] [Algebra L K]
variable [CharZero K] {P : Pole N p}
open AlgebraicGeometry CategoryTheory

def disk (N p : ℕ) [NeZero N] [Fact p.Prime] : InfRing N →+* PS p :=
  (PowerSeries.map (Int.castRingHom ℤ_[p])).comp (chart N)

def cusp (N : ℕ) [NeZero N] : InfRing N →+* L :=
  (Int.castRingHom L).comp (constantCoeff.comp (chart N))

def At (x : Pt N) (a : InfRing N →+* L) : Prop :=
  ∀ r : InfRing N, realize (r : F N) ∈ x.toValuationSubring ∧
    x.evalAt (realize (r : F N)) = a r

theorem at_cusp (N : ℕ) [NeZero N] : At (cuspInftyBar N) (cusp N) := by
  intro r
  let v := cuspInftyBar N
  let f := realize (r : F N)
  let a := cusp N r
  have hr := v.isRational_iff_deg_eq_one.mpr (deg_cuspInftyBar N)
  change f ∈ v.toValuationSubring ∧ v.evalAt f = a
  by_cases he : f = algebraMap L (M N) a
  · rw [he]
    change algebraMap L (M N) ((constantCoeff (chart N r) : ℤ) : L) ∈ v.toValuationSubring ∧
      v.evalAt (algebraMap L (M N) ((constantCoeff (chart N r) : ℤ) : L)) = ((constantCoeff (chart N r) : ℤ) : L)
    rw [map_intCast]
    have hm := intCast_mem v.toValuationSubring (constantCoeff (chart N r))
    refine ⟨hm,?_⟩
    rw [v.evalAt_of_mem hm]
    change v.residueInv (IsLocalRing.residue _ ((constantCoeff (chart N r) : ℤ) : v.toValuationSubring)) = _
    rw [map_intCast,← map_intCast (algebraMap L v.ResidueField),v.residueInv_algebraMap]
  · apply (v.mem_and_evalAt_eq_iff_ord_sub_algebraMap_pos hr f a he).mpr
    rw [ord_cuspInftyBar]
    have hf : (f : LaurentSeries L) = ls L (PowerSeries.map (Int.castRingHom L) (chart N r)) := by
      change coeffEmb L ((r : F N) : E) = _
      rw [← chart_spec,emb_int]
    have hh : ((f - algebraMap L (M N) a : M N) : LaurentSeries L) ≠ 0 :=
      fun h => he (sub_eq_zero.mp (Subtype.ext h))
    change 0 < ((f : LaurentSeries L) - algebraMap L (LaurentSeries L) a).order
    change (f : LaurentSeries L) - algebraMap L (LaurentSeries L) a ≠ 0 at hh
    rw [hf,algebraMap_laurentSeries_eq_single,← HahnSeries.C_apply,← HahnSeries.ofPowerSeries_C,
        ls,← map_sub] at hh ⊢
    apply ord_pos hh
    rw [map_sub,constantCoeff_C,← coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff]
    exact sub_self _

local instance : IsLinearTopology ℤ_[p] ℤ_[p] := linear_padic
open scoped PowerSeries.WithPiTopology

theorem disk_eval (hq : ‖q‖ < 1) (f : InfRing N) :
    atQ hq (disk N p f) = ev hq (chart N f) := by
  have he : (atQ hq).toRingHom.comp (PowerSeries.map (Int.castRingHom ℤ_[p])) = ev hq := by
    have hx : atQ hq X = q := by rw [atQ,coe_aeval,eval₂_X]
    apply hom_eq <;> simp [hx,hq]
  exact DFunLike.congr_fun he _

theorem disk_start (N p : ℕ) [NeZero N] [Fact p.Prime] (K : Type) [Field K]
    [CharZero K] [Algebra ℚ_[p] K] [Algebra L K] :
    (scalar p K).comp (constantCoeff.comp (disk N p)) = (algebraMap L K).comp (cusp N) := by
  ext f
  simp only [disk,cusp,RingHom.comp_apply,← coeff_zero_eq_constantCoeff,coeff_map,
    Int.coe_castRingHom,map_intCast]

theorem disk_end (K : Type) [Field K] [CharZero K] [Algebra ℚ_[p] K] [Algebra L K]
    (z : Parameter P) :
    ∃ a : InfRing N →+* L, At P.x a ∧
      (scalar p K).comp ((atQ z.small).toRingHom.comp (disk N p)) =
        (algebraMap L K).comp a := by
  let b := (scalar p K).comp ((atQ z.small).toRingHom.comp (disk N p))
  obtain ⟨a,ha⟩ := lift_through (algebraMap L K) (algebraMap L K).injective b (by
    intro f
    refine ⟨P.x.evalAt (realize (f : F N)),?_⟩
    change _ = scalar p K (atQ z.small (disk N p f))
    rw [disk_eval]
    exact (chart_at_point (K := K) z f).2)
  refine ⟨a,fun f => ⟨(chart_at_point (K := K) z f).1,?_⟩,(RingHom.ext ha).symm⟩
  apply (algebraMap L K).injective
  rw [ha,(chart_at_point (K := K) z f).2,← disk_eval]
  rfl

def curve_arc (N p : ℕ) [Fact N.Prime] [Fact p.Prime] :
    Spec (CommRingCat.of (PS p)) ⟶ DRModel N :=
  Spec.map (CommRingCat.ofHom (disk N p)) ≫ ιInf ℤ (F N) (IgusaScheme.jFull N)

def curve_point [Fact N.Prime] (a : InfRing N →+* L) :
    Spec (CommRingCat.of L) ⟶ DRModel N :=
  Spec.map (CommRingCat.ofHom a) ≫ ιInf ℤ (F N) (IgusaScheme.jFull N)

theorem curve_specialize [Fact N.Prime] (u : PS p →+* ℤ_[p]) (a : InfRing N →+* L)
    (he : (scalar p K).comp (u.comp (disk N p)) = (algebraMap L K).comp a) :
    Spec.map (CommRingCat.ofHom (scalar p K)) ≫ Spec.map (CommRingCat.ofHom u) ≫ curve_arc N p =
    Spec.map (CommRingCat.ofHom (algebraMap L K)) ≫ curve_point a := by
  unfold curve_arc curve_point
  rw [← Category.assoc (Spec.map (CommRingCat.ofHom u)),← Spec.map_comp,← CommRingCat.ofHom_comp,
    ← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp,he,
    CommRingCat.ofHom_comp,Spec.map_comp,Category.assoc]

end CuspDisk.Infinity
