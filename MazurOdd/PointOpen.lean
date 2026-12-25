import Definitions.Def_GoodReductionJacobian_RelativeGroupLawAlgPointsV2
/-! Points of a commutative group scheme over the integers and affine coordinates. -/
noncomputable section
namespace CuspDisk.Points
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open GoodReductionJacobian.RelativeGroupLaw
variable {G : Scheme.{0}} {g : G ⟶ Spec (CommRingCat.of ℤ)}
  {L : RelativeGroupLaw ℤ g} {hc : L.IsCommutative}
variable {R A B D : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing D]

def move (a : A →+* B) : L.AlgPoints hc A →+ L.AlgPoints hc B :=
  AlgPoints.map a.toIntAlgHom

theorem move_comp (a : A →+* B) (b : B →+* D) (x : L.AlgPoints hc A) :
    move (b.comp a) x = move b (move a x) := by
  exact DFunLike.congr_fun (AlgPoints.map_comp a.toIntAlgHom b.toIntAlgHom) x

variable (j : Spec (CommRingCat.of R) ⟶ G) [IsOpenImmersion j]
def pt (hc : L.IsCommutative) (f : R →+* A) : L.AlgPoints hc A :=
  AlgPoints.ofPoint ⟨Spec.map (CommRingCat.ofHom f) ≫ j, specZIsTerminal.hom_ext _ _⟩

theorem inj : Function.Injective (pt j hc (A := A)) := by
  intro f h he
  have hh : Spec.map (CommRingCat.ofHom f) ≫ j = Spec.map (CommRingCat.ofHom h) ≫ j :=
    congrArg (fun x => (AlgPoints.toPoint x).1) he
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono j).mp hh))

omit [IsOpenImmersion j] in
theorem move_pt (hc : L.IsCommutative) (f : R →+* A) (a : A →+* B) :
    move a (pt j hc f) = pt j hc (a.comp f) := by
  refine AlgPoints.ext (Subtype.ext ?_)
  change Spec.map (CommRingCat.ofHom a) ≫ Spec.map (CommRingCat.ofHom f) ≫ j =
    Spec.map (CommRingCat.ofHom (a.comp f)) ≫ j
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem lift_of_closed [IsLocalRing A] (x : L.AlgPoints hc A)
    (hx : (AlgPoints.toPoint x).1 (IsLocalRing.closedPoint A) ∈ Set.range j) :
    ∃ f : R →+* A, pt j hc f = x := by
  let u := (AlgPoints.toPoint x).1
  have h : Set.range u ⊆ Set.range j := by
    rintro _ ⟨a,rfl⟩
    exact ((IsLocalRing.specializes_closedPoint a).map u.continuous).mem_open
      (IsOpenImmersion.isOpen_range j) hx
  let v := IsOpenImmersion.lift j u h
  refine ⟨(Spec.preimage v).hom,AlgPoints.ext (Subtype.ext ?_)⟩
  change Spec.map (Spec.preimage v) ≫ j = u
  rw [Spec.map_preimage]
  exact IsOpenImmersion.lift_fac j u h

theorem lift_of_map [IsLocalRing A] [IsLocalRing B] (a : A →+* B) [IsLocalHom a]
    (x : L.AlgPoints hc A) (f : R →+* B) (hx : move a x = pt j hc f) :
    ∃ u : R →+* A, pt j hc u = x := by
  apply lift_of_closed j x
  have h : Spec.map (CommRingCat.ofHom a) ≫ (AlgPoints.toPoint x).1 =
      Spec.map (CommRingCat.ofHom f) ≫ j := congrArg (fun t => (AlgPoints.toPoint t).1) hx
  refine ⟨(Spec.map (CommRingCat.ofHom f)) (IsLocalRing.closedPoint B), ?_⟩
  rw [← Scheme.Hom.comp_apply,← h,Scheme.Hom.comp_apply]
  exact congrArg (AlgPoints.toPoint x).1 (IsLocalRing.comap_closedPoint a)

end CuspDisk.Points
