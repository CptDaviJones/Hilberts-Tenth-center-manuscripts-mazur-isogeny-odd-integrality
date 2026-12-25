import MazurOdd.GraphPair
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

open P2MW.S_AlgebraicGeometry_RelPicard_isLFPSurj_relSubPicPresheaf_algEquivZeroCut_baseChange_of_twoLineDegenerations.AlgebraicGeometry.RelPicard.HeadCut
open P2MW.S_AlgebraicGeometry_RelPicard_isLFPSurj_relSubPicPresheaf_algEquivZeroCut_baseChange_of_twoLineDegenerations.AlgebraicGeometry.RelPicard.HeadTransport

theorem on_fibre (X : DRModelPackage N) (I : X.LegTwoInputV2)
    {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of ℤ)) [LocallyOfFiniteType t]
    (B : RigidifiedLineBundle (DRModel.toBase N) X.εinf t) :
    ∀ (x : T) {k : Type} [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ T),
        Set.range ⇑s ⊆ {x} → IsAlgEquivZero (fibreAt (DRModel.toBase N) t s)
          (fibreModule (DRModel.toBase N) t s B.L) →
        ∀ {k' : Type} [Field k'] [IsAlgClosed k'] (s' : Spec (CommRingCat.of k') ⟶ T),
        Set.range ⇑s' ⊆ {x} → IsAlgEquivZero (fibreAt (DRModel.toBase N) t s')
          (fibreModule (DRModel.toBase N) t s' B.L) := by
  let c := DRModel.toBase N
  let U := X.smoothLocus
  let ε := X.εinf
  haveI := X.isProper
  haveI := X.flat
  have good := range_fst_subset_of_smooth_of_hUmax c U (fun W hW => by
    haveI := hW
    exact X.smoothLocus_maximal W (SmoothOfRelativeDimension.smooth 1 _))
    I.hH0 ε X.εinf_mem_smoothLocus
  exact isAlgEquivZero_fibre_of_range_subset_singleton_of_twoLineDegenerations
    ℤ c I.𝒱 I.hH0 U ε X.εinf_mem_smoothLocus good I.hgred I.genus I.hg I.hbadV5 t B

theorem trivial_fibre (B : RigidifiedLineBundle c ε t)
    [IsAlgClosed K] (f : Spec (CommRingCat.of K) ⟶ T)
    (h : Nonempty ((B.pullbackAlong (show SchemeHomOver (f ≫ t) t from ⟨f,rfl⟩)).L ≅ 𝟙_ _)) :
    IsAlgEquivZero (fibreAt c t f) (fibreModule c t f B.L) := by
  let ψ : SchemeHomOver (f ≫ t) t := ⟨f,rfl⟩
  let a := pullback.fst (pullback.snd c t) f
  let b := pullback.snd (pullback.snd c t) f
  let e : pullback (pullback.snd c t) f ⟶ pullback c (f ≫ t) :=
    pullback.lift (a ≫ pullback.fst c t) b (by
      simp only [a,b,Category.assoc,pullback.condition,pullback.condition_assoc])
  have he : e ≫ baseChangeSnd c ψ = a := by
    apply pullback.hom_ext
    · simp only [e,baseChangeSnd,Category.assoc,pullback.lift_fst,Category.comp_id]
    · simp only [e,baseChangeSnd,Category.assoc,pullback.lift_snd,pullback.lift_snd_assoc,ψ]
      exact pullback.condition.symm
  obtain ⟨i⟩ := h
  have iso : (Scheme.Modules.pullback a).obj B.L ≅ 𝟙_ _ :=
    (Scheme.Modules.pullbackCongr he.symm).app B.L ≪≫
    ((Scheme.Modules.pullbackComp e (baseChangeSnd c ψ)).app B.L).symm ≪≫
      (Scheme.Modules.pullback e).mapIso i ≪≫ Scheme.Modules.pullbackUnitIso e
  have hu := fibrewiseAlgEquivZero_unit (c := c) (ε := ε) t K f
  exact hu.of_iso (Scheme.Modules.pullbackUnitIso a ≪≫ iso.symm)

theorem graph_zero [IsSeparated c] (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)]
    (u v : SchemeHomOver t c) (hu : Set.range u.1.base ⊆ (U : Set C))
    (hv : Set.range v.1.base ⊆ (U : Set C)) [IsAlgClosed K]
    (f : Spec (CommRingCat.of K) ⟶ T) (he : f ≫ u.1 = f ≫ v.1) :
    IsAlgEquivZero (fibreAt c t f) (fibreModule c t f
      (RigidifiedLineBundle.ofInvertible (ε := ε) _ (graph_inv U u v hu hv)).L) := by
  apply trivial_fibre
  let ψ : SchemeHomOver (f ≫ t) t := ⟨f,rfl⟩
  obtain ⟨i⟩ := local_rigid (ε := ε) _ (graph_inv U u v hu hv) ψ
  obtain ⟨j⟩ := graph_map U u v hu hv ψ
  obtain ⟨k⟩ := graph_diag U (overComp u ψ) (overComp v ψ)
    (by rintro _ ⟨x,rfl⟩; exact hu ⟨f x,rfl⟩) he
  exact ⟨i ≪≫ j ≪≫ k⟩

end CuspDisk.Generic.Fibre
