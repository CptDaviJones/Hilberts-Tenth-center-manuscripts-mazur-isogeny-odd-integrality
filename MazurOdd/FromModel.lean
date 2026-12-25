import MazurOdd.OpenDisk
/-! An integral morphism on a neighbourhood, pinned on geometric points.
The induced PS-valued point, the endpoints and its alignment over the
Laurent series field are all conclusions. -/
noncomputable section
namespace CuspDisk.Generic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open ModularCurve AlgebraicCurve StablePlace CuspDisk.Infinity CuspDisk.Shrink
open CuspDisk.Points CuspDisk.Neron PowerSeries TrivSqZeroExt
open scoped KaehlerDifferential Classical
variable {N p : ℕ} [Fact N.Prime] [Fact p.Prime] {K : Type} [Field K]
variable [Algebra ℚ_[p] K] [Algebra L K]
variable {J : JZeroNeronIdentityComponent N}
open MazurDescent
open AlgebraicCurve.TwoChartIntegralModel
variable {P : Pole N p}

/-- A local Abel–Jacobi map, at the special point at infinity. Its
normalization is specified on the characteristic-zero points of the chart. -/
structure Neighbourhood (J : JZeroNeronIdentityComponent N) (p : ℕ) [Fact p.Prime] where
  U : Scheme.{0}
  u : U ⟶ DRModel N
  [openU : IsOpenImmersion u]
  contains : origin N p ∈ Set.range u
  β : U ⟶ J.G
  base : ∀ w : Spec (CommRingCat.of L) ⟶ U, w ≫ u = curve_point (cusp N) →
    asPoint J (w ≫ β) = 0
  on_points : ∀ (X : Pt N) (hd : X.deg = 1) (a : InfRing N →+* L), At X a →
    ∀ w : Spec (CommRingCat.of L) ⟶ U, w ≫ u = curve_point a →
    asPoint J (w ≫ β) = rational J (difference N X (cuspInftyBar N)
      (hd.trans (deg_cuspInftyBar N).symm))

attribute [instance] Neighbourhood.openU

def GenericAt (d : Neighbourhood J p) (y : Pts J.comm (M N)) : Prop :=
  ∃ w : Spec (CommRingCat.of (M N)) ⟶ d.U,
    w ≫ d.u = genericPt N ∧ asPoint J (w ≫ d.β) = y

theorem moved_points {U : Scheme.{0}} {A B D : Type} [CommRing A] [CommRing B] [Field D]
    (β : U ⟶ J.G) (b : Spec (CommRingCat.of A) ⟶ U) (w : Spec (CommRingCat.of B) ⟶ U)
    (i : A →+* D) (k : B →+* D) (h : spec i ≫ b = spec k ≫ w) :
    move i (asPoint J (b ≫ β)) = move k (asPoint J (w ≫ β)) := by
  refine RelativeGroupLaw.AlgPoints.ext (Subtype.ext ?_)
  change spec i ≫ b ≫ β = spec k ≫ w ≫ β
  rw [← Category.assoc,h,Category.assoc]

theorem over_model (K : Type) [Field K] [CharZero K] [Algebra ℚ_[p] K] [Algebra L K]
    (z : Parameter P) (d : Neighbourhood J p) :
    ∃ (a : Arc J K z) (y : Pts J.comm (M N)),
      a.ι = algebraMap L K ∧ GenericAt d y ∧ Agrees K a.x y := by
  obtain ⟨b,hb⟩ := disk_lift d.u d.contains
  let x := asPoint J (b ≫ d.β)
  have h0 : move (PowerSeries.constantCoeff (R := ℤ_[p])) x = 0 := by
    apply point_inj J (scalar p K) (scalar_inj _ _)
    rw [map_zero]
    have hh := disk_endpoint d.u d.β b hb _ _ (disk_start N p K) _ d.base
    rwa [map_zero] at hh
  obtain ⟨g,hg,he⟩ := disk_end K z
  have hx := disk_endpoint d.u d.β b hb _ _ he _ (d.on_points _ P.deg _ hg)
  let a : Arc J K z := ⟨algebraMap L K,x,h0,hx⟩
  have h : spec (ιP K p) ≫ b ≫ d.u = spec (ιM K N) ≫ genericPt N := by
    rw [hb,generic_spec_square]
  obtain ⟨w,hw,hw'⟩ := lift_square d.u b _ _ _ h
  refine ⟨a,asPoint J (w ≫ d.β),rfl,⟨w,hw,rfl⟩,?_⟩
  exact moved_points d.β b w _ _ hw'

theorem comparison_from_generic [CharZero K]
    (z : Parameter P) (a : Arc J K z) (ha : a.ι = algebraMap L K)
    (y : Pts J.comm (M N)) (h : Agrees K a.x y)
    (input : ∀ t : HeckeAlg, ∃ (T : Operator J t) (C : Chart J.comm p) (U : EndΩ N),
      Paired N (heckeEvalBar (heckeOperatorsCommuteBar N) t) U ∧
      (∀ f : Lat N, U (omega N f) = omega N (t • f)) ∧
      ∀ v : C.R →+* DualNumber (M N), pt C.j J.comm v = tangent (T.action y) →
        ∀ w ∈ regularDifferentialsBar N, U w ∈ pulled C v) :
    Comparison a := by
  intro t
  obtain ⟨T,C,U,hU,hU',hh⟩ := input t
  obtain ⟨v,hv⟩ := tangent_coord K C (T.action y)
  refine ⟨T,C,U,hU,hU',fun w hw => ?_⟩
  rw [ha]
  have h' : Agrees K (T.action a.x) (T.action y) := by
    unfold Agrees at *
    rw [T.natural,T.natural,h]
  exact agree_span _ _ h' C v hv (hh v hv w hw)

end CuspDisk.Generic
