import MazurOdd.BadOpen
/-! Compute the restriction of the scheme generic point on an affine chart. -/
noncomputable section
namespace CuspDisk.Generic.Fibre
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open NeronModelInfra GoodReductionJacobian ModularCurve AlgebraicGeometry.RelPicard
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve IsLocalRing CuspDisk.Infinity CuspDisk.Neron
open StablePlace MazurDescent CuspDisk.Points CuspDisk.Shrink
open scoped Classical
variable {N p : ℕ} [Fact N.Prime] [Fact p.Prime]
variable {C T S : Scheme.{0}} {c : C ⟶ Spec (CommRingCat.of ℤ)}
  {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℤ))) c}
  {t : T ⟶ Spec (CommRingCat.of ℤ)} {s : S ⟶ Spec (CommRingCat.of ℤ)}
  {D : RelativePic0Designation ℤ c}
variable {R : Type} [CommRing R] {K : Type} [Field K]

set_option maxHeartbeats 260000
open AlgebraicCurve.TwoChartIntegralModel

theorem affine_chart {Y : Scheme.{0}} {A : CommRingCat.{0}} (j : Spec A ⟶ Y)
    [IsOpenImmersion j] :
    Spec.map ((j.appIso ⊤).hom ≫ (Scheme.ΓSpecIso A).hom) ≫
      ((isAffineOpen_top _).image_of_isOpenImmersion j).fromSpec = j := by
  have h := IsAffineOpen.SpecMap_appLE_fromSpec j ((isAffineOpen_top _).image_of_isOpenImmersion j)
    (isAffineOpen_top _) (j.preimage_image_eq ⊤).ge
  rw [IsAffineOpen.fromSpec_top,Iso.eq_inv_comp,Scheme.isoSpec_Spec_hom] at h
  rw [Spec.map_comp,Category.assoc]
  rw [Scheme.Hom.appIso_hom']
  exact h

theorem map_chart {Y Z : Scheme.{0}} {A : CommRingCat.{0}} (j : Spec A ⟶ Y)
    [IsOpenImmersion j] (f : Z ⟶ Y) {z : Z} (hz : f z ∈ j ''ᵁ ⊤)
    (a : Z.presheaf.stalk z ⟶ CommRingCat.of K) (g : A ⟶ CommRingCat.of K)
    (h : (Scheme.ΓSpecIso A).inv ≫ (j.appIso ⊤).inv ≫ f.app (j ''ᵁ ⊤) ≫
      Z.presheaf.germ _ z hz ≫ a = g) :
    Spec.map a ≫ Z.fromSpecStalk z ≫ f = Spec.map g ≫ j := by
  let V := j ''ᵁ ⊤
  have hv : IsAffineOpen V := (isAffineOpen_top _).image_of_isOpenImmersion j
  rw [← Scheme.SpecMap_stalkMap_fromSpecStalk, ← hv.fromSpecStalk_eq_fromSpecStalk hz,
    IsAffineOpen.fromSpecStalk,← Spec.map_comp_assoc,← Spec.map_comp_assoc,
    Scheme.Hom.germ_stalkMap_assoc]
  have hh : f.app V ≫ Z.presheaf.germ _ z hz ≫ a = (j.appIso ⊤).hom ≫ (Scheme.ΓSpecIso A).hom ≫ g := by
    rw [← h, Iso.hom_inv_id_assoc,Iso.hom_inv_id_assoc]
  rw [hh,← Category.assoc (j.appIso ⊤).hom,Spec.map_comp_assoc,affine_chart]


end CuspDisk.Generic.Fibre
