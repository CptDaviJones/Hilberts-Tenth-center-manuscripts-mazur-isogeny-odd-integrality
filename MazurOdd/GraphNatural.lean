import MazurOdd.BaseGraph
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

set_option maxHeartbeats 420000

theorem over_fixed (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℤ))) c)
    (ψ : SchemeHomOver s t) : overComp (fixed ε t) ψ = fixed ε s := by
  apply Subtype.ext
  change ψ.1 ≫ t ≫ ε.1 = s ≫ ε.1
  rw [← Category.assoc,ψ.2]

theorem over_poincare (B : RigidifiedLineBundle c ε D.toBase) (b : SchemeHomOver t D.toBase)
    (ψ : SchemeHomOver s t) :
    Nonempty ((B.pullbackAlong (overComp b ψ)).L ≅
      (Scheme.Modules.pullback (baseChangeSnd c ψ)).obj (B.pullbackAlong b).L) := by
  have he : baseChangeSnd c (overComp b ψ) = baseChangeSnd c ψ ≫ baseChangeSnd c b := by
    apply pullback.hom_ext
    · rw [Category.assoc,BaseChange.baseChangeSnd_fst',BaseChange.baseChangeSnd_fst',BaseChange.baseChangeSnd_fst']
    · rw [Category.assoc,BaseChange.baseChangeSnd_snd',BaseChange.baseChangeSnd_snd',
        ← Category.assoc,BaseChange.baseChangeSnd_snd',Category.assoc]
      rfl
  exact ⟨(Scheme.Modules.pullbackCongr he).app B.L ≪≫
      ((Scheme.Modules.pullbackComp _ _).app B.L).symm⟩

theorem over_graph [IsSeparated c] (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)]
    (B : RigidifiedLineBundle c ε D.toBase) (b : SchemeHomOver t D.toBase)
    (u : SchemeHomOver t c) (hu : Set.range u.1.base ⊆ (U : Set C))
    (hε : Set.range ε.1.base ⊆ (U : Set C))
    (h : Nonempty ((B.pullbackAlong b).L ≅ graphDiff u (fixed ε t))) (ψ : SchemeHomOver s t) :
    Nonempty ((B.pullbackAlong (overComp b ψ)).L ≅ graphDiff (overComp u ψ) (fixed ε s)) := by
  obtain ⟨e⟩ := h
  obtain ⟨a⟩ := over_poincare (D := D) B b ψ
  obtain ⟨z⟩ := graph_map U u (fixed ε t) hu (by rintro _ ⟨x,rfl⟩; exact hε ⟨t x,rfl⟩) ψ
  rw [over_fixed] at z
  exact ⟨a ≪≫ (Scheme.Modules.pullback (baseChangeSnd c ψ)).mapIso e ≪≫ z⟩

theorem near_smooth (X : DRModelPackage N) [IsLocalRing R]
    {a : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of ℤ)}
    (w : SchemeHomOver a (DRModel.toBase N))
    (hw : w.1 (closedPoint R) = (a ≫ X.εinf.1) (closedPoint R)) :
    Set.range w.1.base ⊆ (X.smoothLocus : Set (DRModel N)) := by
  rintro _ ⟨x,rfl⟩
  apply ((specializes_closedPoint x).map w.1.continuous).mem_open X.smoothLocus.isOpen
  rw [hw]
  exact X.εinf_mem_smoothLocus ⟨a (closedPoint R),rfl⟩


end CuspDisk.Generic.Fibre
