import MazurOdd.MarkedCert
noncomputable section
namespace CuspDisk.Generic.Fibre
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open NeronModelInfra GoodReductionJacobian ModularCurve AlgebraicGeometry.RelPicard
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve IsLocalRing CuspDisk.Infinity CuspDisk.Neron
open StablePlace MazurDescent CuspDisk.Points CuspDisk.Shrink
open scoped Classical
variable {N p : ℕ} [Fact N.Prime] [Fact p.Prime]
open P2MW.S_ModularCurve_exists_dRModelPackage_ffPin
open AlgebraicCurve.TwoChartIntegralModel
set_option maxHeartbeats 550000


def projM (X : DRModelPackage N) : X.Mη.C ⟶ DRModel N :=
  X.eη ≫ pullback.fst (DRModel.toBase N) (Spec.map (CommRingCat.ofHom (algebraMap ℤ L)))

def epsRing (N : ℕ) [Fact N.Prime] : InfRing N →+* ℤ :=
  PowerSeries.constantCoeff.comp (chart N)

theorem marked_eq {X : DRModelPackage N} (h : CuspMark X) :
    X.εinf.1 = Spec.map (CommRingCat.ofHom (epsRing N)) ≫ ιInf ℤ (F N) (IgusaScheme.jFull N) := by
  obtain ⟨φ,hφ,hc⟩ := h
  have he : φ.toRingHom = epsRing N := by
    ext1 r
    change φ r = PowerSeries.constantCoeff (chart N r)
    apply (Int.cast_injective (α := ℚ))
    rw [hc,← chart_spec,asQ,RingHom.comp_apply,laurentMap_coeff,Int.coe_castRingHom,
        ← PowerSeries.coeff_zero_eq_constantCoeff]
    exact congrArg (fun z : ℤ => (z : ℚ)) (HahnSeries.ofPowerSeries_apply_coeff (chart N r) 0)
  rw [hφ,he]

theorem eps_L {X : DRModelPackage N} (h : CuspMark X) :
    spec (algebraMap ℤ L) ≫ X.εinf.1 = curve_point (cusp N) := by
  rw [marked_eq h,spec,← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp]
  rfl

theorem proj_cusp (X : DRModelPackage N)
    (h : gen X.Mη ≫ projM X = genericPt N) :
    (X.Mη.pointEquivPlace.symm (cuspInftyBar N)).1 ≫ projM X = curve_point (cusp N) := by
  let w := cuspInftyBar N
  let i := w.toValuationSubring.subtype
  let u := (generic N).codRestrict w.toValuationSubring (fun r => by
    rw [generic_spec]; exact (at_cusp N r).1)
  let a := Spec.map (CommRingCat.ofHom u) ≫ ιInf ℤ (F N) (IgusaScheme.jFull N)
  have he : spec i ≫ a = genericPt N := by
    unfold a spec
    rw [← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp]
    rfl
  obtain ⟨b,hb,hb'⟩ := at_place X.Mη w
  have hi : Function.Injective i := fun _ _ he => Subtype.ext he
  let : IsDominant (spec i) := by
    constructor
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical i).mpr
    rw [(RingHom.injective_iff_ker_eq_bot i).mp hi]
    exact bot_le
  have := X.isProper
  have eq : b ≫ projM X = a := by
    apply ext_of_isDominant_of_isSeparated (DRModel.toBase N) (specZIsTerminal.hom_ext _ _) (spec i)
    rw [← Category.assoc,hb,h,he]
  have hc : (residue w (degree_one w)).comp u = cusp N := by
    ext1 r
    rw [RingHom.comp_apply,residue_eq]
    change w.evalAt (generic N r) = _
    rw [generic_spec]
    exact (at_cusp N r).2
  rw [← hb',Category.assoc,eq]
  unfold a spec
  rw [← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp,hc]
  rfl

theorem eps_place {X : DRModelPackage N} (mark : CuspMark X)
    (h : gen X.Mη ≫ projM X = genericPt N)
    (x : {q : Spec (CommRingCat.of L) ⟶ X.Mη.C // q ≫ X.Mη.toBase = 𝟙 _})
    (hx : x.1 ≫ projM X = spec (algebraMap ℤ L) ≫ X.εinf.1) :
    X.Mη.pointEquivPlace x = cuspInftyBar N := by
  apply X.Mη.pointEquivPlace.eq_symm_apply.mp
  apply Subtype.ext
  apply (cancel_mono X.eη).mp
  apply pullback.hom_ext
  · rw [Category.assoc,Category.assoc]
    exact (hx.trans (eps_L mark)).trans (proj_cusp X h).symm
  · rw [Category.assoc,Category.assoc,X.heη,x.2,(X.Mη.pointEquivPlace.symm (cuspInftyBar N)).2]

end CuspDisk.Generic.Fibre
