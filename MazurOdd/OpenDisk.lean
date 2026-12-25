import MazurOdd.GenericPull
/-! Passage from an open neighbourhood of the cusp on the integral model
to the group-valued arc, and comparison of both specializations. -/
noncomputable section
namespace CuspDisk.Generic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open ModularCurve AlgebraicCurve StablePlace CuspDisk.Infinity CuspDisk.Shrink
open CuspDisk.Points CuspDisk.Neron PowerSeries TrivSqZeroExt
open scoped KaehlerDifferential Classical
variable {N p : ℕ} [Fact N.Prime] [Fact p.Prime] {K : Type} [Field K]
variable [Algebra ℚ_[p] K] [Algebra L K]
variable {J : JZeroNeronIdentityComponent N}
open GoodReductionJacobian.RelativeGroupLaw
open AlgebraicCurve.TwoChartIntegralModel

variable {A B D : Type} [CommRing A] [Field B] [Field D]
variable {U X : Scheme.{0}}

def spec (i : A →+* B) := Spec.map (CommRingCat.ofHom i)

theorem lift_square (u : U ⟶ X) [IsOpenImmersion u]
    (x : Spec (CommRingCat.of A) ⟶ U) (y : Spec (CommRingCat.of B) ⟶ X)
    (i : A →+* D) (k : B →+* D)
    (h : spec i ≫ x ≫ u = spec k ≫ y) :
    ∃ b : Spec (CommRingCat.of B) ⟶ U, b ≫ u = y ∧ spec i ≫ x = spec k ≫ b := by
  have hh : Set.range y ⊆ Set.range u := by
    rintro _ ⟨z,rfl⟩
    let s := IsLocalRing.closedPoint D
    refine ⟨x (spec i s),?_⟩
    rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,h,Scheme.Hom.comp_apply]
    exact congrArg y (Subsingleton.elim _ _)
  let b := IsOpenImmersion.lift u y hh
  have he : b ≫ u = y := IsOpenImmersion.lift_fac u y hh
  exact ⟨b,he,(cancel_mono u).mp (by rw [Category.assoc,Category.assoc,he,h])⟩

def asPoint (J : JZeroNeronIdentityComponent N)
    (x : Spec (CommRingCat.of A) ⟶ J.G) : Pts J.comm A :=
  AlgPoints.ofPoint ⟨x,specZIsTerminal.hom_ext _ _⟩

theorem point_inj [IsDomain A] (J : JZeroNeronIdentityComponent N)
    (i : A →+* B) (hi : Function.Injective i) :
    Function.Injective (move (hc := J.comm) i) := by
  let : IsSeparated J.g := J.separated
  let : IsDominant (spec i) := by
    constructor
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical i).mpr
    rw [(RingHom.injective_iff_ker_eq_bot i).mp hi]
    exact bot_le
  intro x y he
  refine AlgPoints.ext (Subtype.ext ?_)
  exact ext_of_isDominant_of_isSeparated J.g (specZIsTerminal.hom_ext _ _)
    (spec i) (congrArg (fun z => (AlgPoints.toPoint z).1) he)

def genericPt (N : ℕ) [Fact N.Prime] : Spec (CommRingCat.of (M N)) ⟶ DRModel N :=
  spec (generic N) ≫ ιInf ℤ (F N) (IgusaScheme.jFull N)

theorem generic_spec_square :
    spec (ιP K p) ≫ curve_arc N p = spec (ιM K N) ≫ genericPt N := by
  unfold curve_arc genericPt spec
  rw [← Category.assoc,← Category.assoc,← Spec.map_comp,← Spec.map_comp,
    ← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp,generic_square]

def origin (N p : ℕ) [Fact N.Prime] [Fact p.Prime] : DRModel N :=
  (Spec.map (CommRingCat.ofHom (constantCoeff (R := ℤ_[p]))) ≫ curve_arc N p)
    (IsLocalRing.closedPoint ℤ_[p])

theorem disk_lift (u : U ⟶ DRModel N) [IsOpenImmersion u]
    (hu : origin N p ∈ Set.range u) :
    ∃ a : Spec (CommRingCat.of (PS p)) ⟶ U, a ≫ u = curve_arc N p := by
  have h : Set.range (curve_arc N p) ⊆ Set.range u := by
    rintro _ ⟨z,rfl⟩
    apply ((IsLocalRing.specializes_closedPoint z).map (curve_arc N p).continuous).mem_open
      (IsOpenImmersion.isOpen_range u)
    change curve_arc N p (IsLocalRing.closedPoint (PS p)) ∈ _
    rw [← IsLocalRing.comap_closedPoint (constantCoeff (R := ℤ_[p]))]
    exact hu
  exact ⟨_,IsOpenImmersion.lift_fac u _ h⟩

theorem disk_endpoint [CharZero K] (u : U ⟶ DRModel N) [IsOpenImmersion u]
    (β : U ⟶ J.G) (b : Spec (CommRingCat.of (PS p)) ⟶ U) (hb : b ≫ u = curve_arc N p)
    (a : InfRing N →+* L) (v : PS p →+* ℤ_[p])
    (h : (scalar p K).comp (v.comp (disk N p)) = (algebraMap L K).comp a)
    (D : Pts J.comm L) (hD : ∀ w : Spec (CommRingCat.of L) ⟶ U,
      w ≫ u = curve_point a → asPoint J (w ≫ β) = D) :
    move (scalar p K) (move v (asPoint J (b ≫ β))) = move (algebraMap L K) D := by
  have h' : spec ((scalar p K).comp v) ≫ b ≫ u = spec (algebraMap L K) ≫ curve_point a := by
    unfold spec
    rw [hb,CommRingCat.ofHom_comp,Spec.map_comp,Category.assoc]
    exact curve_specialize _ _ h
  obtain ⟨w,hw,hw'⟩ := lift_square u b _ _ _ h'
  rw [← hD w hw,← move_comp]
  refine AlgPoints.ext (Subtype.ext ?_)
  change spec ((scalar p K).comp v) ≫ b ≫ β = spec (algebraMap L K) ≫ w ≫ β
  rw [← Category.assoc,hw',Category.assoc]

end CuspDisk.Generic
