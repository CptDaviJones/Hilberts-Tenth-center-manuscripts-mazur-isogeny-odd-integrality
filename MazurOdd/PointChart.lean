import MazurOdd.SpanZero
/-! An actual affine chart, chosen at the reduction of the identity section. -/
noncomputable section
namespace CuspDisk.Points
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open GoodReductionJacobian.RelativeGroupLaw
variable {G : Scheme.{0}} {g : G ⟶ Spec (CommRingCat.of ℤ)}
  {L : RelativeGroupLaw ℤ g} {hc : L.IsCommutative}
variable {R A B D : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing D]


open CuspDisk.Shrink PowerSeries TrivSqZeroExt
variable {p : ℕ} [Fact p.Prime] {q : ℤ_[p]}

structure Chart (hc : L.IsCommutative) (p : ℕ) [Fact p.Prime] where
  R : CommRingCat.{0}
  j : Spec R ⟶ G
  [openJ : IsOpenImmersion j]
  e : R →+* ℤ_[p]
  unit : pt j hc e = 0

attribute [instance] Chart.openJ

theorem chart_exists (hc : L.IsCommutative) (p : ℕ) [Fact p.Prime] :
    Nonempty (Chart hc p) := by
  let z := (AlgPoints.toPoint (0 : Pts hc ℤ_[p])).1 (IsLocalRing.closedPoint ℤ_[p])
  let i := G.affineCover.idx z
  let U := G.affineCover.X i
  let W := Γ(U, ⊤)
  let j : Spec (CommRingCat.of W) ⟶ G := U.isoSpec.inv ≫ G.affineCover.f i
  have hj : z ∈ Set.range j := by
    obtain ⟨y,hy⟩ := G.affineCover.covers z
    refine ⟨U.isoSpec.hom y,?_⟩
    rw [← Scheme.Hom.comp_apply]
    simp only [j,← Category.assoc,Iso.hom_inv_id,Category.id_comp]
    exact hy
  let : IsOpenImmersion j := by exact (inferInstance : IsOpenImmersion (U.isoSpec.inv ≫ G.affineCover.f i))
  obtain ⟨e,he⟩ := lift_of_closed j (0 : Pts hc ℤ_[p]) hj
  exact ⟨⟨CommRingCat.of W,j,e,he⟩⟩

def Chart.coordinates (C : Chart hc p) (x : Pts hc (PS p)) : C.R →+* DualNumber (PS p) :=
  (velocity_coord C.j C.e C.unit x).choose

theorem Chart.coordinates_eq (C : Chart hc p) (x : Pts hc (PS p)) :
    pt C.j hc (C.coordinates x) = velocity x :=
  (velocity_coord C.j C.e C.unit x).choose_spec

end CuspDisk.Points
