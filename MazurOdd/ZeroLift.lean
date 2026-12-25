import MazurOdd.OtherCusp
/-! An actual specialization along the local ring of the second cusp.
The integral map is only requested on an open containing the special
point at infinity and the characteristic-zero point at the other cusp. -/
noncomputable section
namespace CuspDisk.Generic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open ModularCurve AlgebraicCurve StablePlace CuspDisk.Infinity CuspDisk.Shrink
open CuspDisk.Points CuspDisk.Neron PowerSeries TrivSqZeroExt
open scoped KaehlerDifferential Classical
variable {N p : ℕ} [Fact N.Prime] [Fact p.Prime] {K : Type} [Field K]
variable [Algebra ℚ_[p] K] [Algebra L K]
variable {J : JZeroNeronIdentityComponent N}

open AlgebraicCurve.TwoChartIntegralModel MazurDescent

def hasZero (d : Neighbourhood J p) : Prop :=
  curve_point (valueZero N) (IsLocalRing.closedPoint L) ∈ Set.range d.u

def branchZero (N : ℕ) [Fact N.Prime] :
    Spec (CommRingCat.of ↥(other N)) ⟶ DRModel N :=
  Spec.map (CommRingCat.ofHom (toOther N)) ≫ ιInf ℤ (F N) (IgusaScheme.jFull N)

theorem at_generic (N : ℕ) [Fact N.Prime] :
    spec (other N).subtype ≫ branchZero N = genericPt N := by
  unfold spec branchZero genericPt
  rw [← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp]
  rfl

theorem at_closed (N : ℕ) [Fact N.Prime] :
    spec (residue (cuspZeroBar N) (deg_cuspZeroBar N)) ≫ branchZero N =
      curve_point (valueZero N) := by
  unfold spec branchZero curve_point
  rw [← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp]
  rfl

theorem branch_lift (d : Neighbourhood J p) (h : hasZero d) :
    ∃ b : Spec (CommRingCat.of ↥(other N)) ⟶ d.U, b ≫ d.u = branchZero N := by
  have hr : Set.range (branchZero N) ⊆ Set.range d.u := by
    rintro _ ⟨z,rfl⟩
    apply ((IsLocalRing.specializes_closedPoint z).map (branchZero N).continuous).mem_open
      (IsOpenImmersion.isOpen_range d.u)
    unfold hasZero at h
    let k := residue (cuspZeroBar N) (deg_cuspZeroBar N)
    let : IsLocalHom k := residue_local _ _
    rw [← at_closed,Scheme.Hom.comp_apply] at h
    change branchZero N (PrimeSpectrum.comap k (IsLocalRing.closedPoint L)) ∈ _ at h
    rw [IsLocalRing.comap_closedPoint] at h
    exact h
  exact ⟨_,IsOpenImmersion.lift_fac d.u _ hr⟩

theorem specialize_zero (d : Neighbourhood J p) (h : hasZero d)
    (y : Y J) (hy : GenericAt d y) : SpecializesTo J y (cuspidalClass N) := by
  obtain ⟨b,hb⟩ := branch_lift d h
  obtain ⟨w,hw,rfl⟩ := hy
  let i := (other N).subtype
  let k := residue (cuspZeroBar N) (deg_cuspZeroBar N)
  have he : spec i ≫ b = w := by
    apply (cancel_mono d.u).mp
    rw [Category.assoc,hb,hw]
    exact at_generic N
  refine ⟨↥(other N),inferInstance,inferInstance,i,k,asPoint J (b ≫ d.β),
    fun _ _ e => Subtype.ext e,?_,?_⟩
  · rw [← he,Category.assoc]
    rfl
  · have hh : (spec k ≫ b) ≫ d.u = curve_point (valueZero N) := by
      rw [Category.assoc,hb]
      exact at_closed N
    have hl := d.on_points _ (deg_cuspZeroBar N) _ (at_zero N) _ hh
    rw [Category.assoc] at hl
    exact hl

/-- Only geometric data on the curve and a *prime* trace comparison.
There is no full-rank condition and no detection assumption. -/
def PrimeInput (N p : ℕ) [Fact N.Prime] [Fact p.Prime] : Prop :=
  ∃ (J : JZeroNeronIdentityComponent N) (d : Neighbourhood J p),
    hasZero d ∧ ∀ y, GenericAt d y → Traces p y

theorem contradiction_of_prime_input (hn : N = 11 ∨ 17 ≤ N) (ho : 2 < p)
    (geo : PrimeInput N p) (P : Pole N p) (z : Parameter P) : False := by
  obtain ⟨J,d,hz,htr⟩ := geo
  let K := AlgebraicClosure ℚ_[p]
  let : Algebra L K := (IsAlgClosed.lift (R := ℚ) (S := L) (M := K)).toRingHom.toAlgebra
  obtain ⟨a,y,ha,hg,h⟩ := over_model K z d
  exact two_cusps hn ho a ha y h (htr y hg) (specialize_zero d hz y hg)

theorem prime_conditional
    (geo : ∀ (N p : ℕ) [Fact N.Prime] [Fact p.Prime],
      N = 11 ∨ 17 ≤ N → 2 < p → PrimeInput N p) : Frozen := by
  intro E hE K Q hp hn hs p hl ho hd
  let : Fact (addOrderOf Q).Prime := ⟨hp⟩
  let : Fact p.Prime := ⟨hl⟩
  obtain ⟨P,_,⟨z⟩⟩ := point_native hp (by omega) E Q rfl hs hd
  exact contradiction_of_prime_input hn ho (geo _ _ hn ho) P z

end CuspDisk.Generic
