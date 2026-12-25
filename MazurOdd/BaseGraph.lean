import MazurOdd.GraphFibre
/-! Pull back along any local scheme whose closed point is on the
chosen section. The argument uses the two-stratum openness, not good
reduction. The pullback calculation specializes FLT's
Def_AlgebraicGeometry_RelPicardAlgEquivZeroCut.lean, 9e5f05a1,
Copyright 2026 Anthropic PBC, Apache-2.0. -/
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

set_option maxHeartbeats 315000
theorem along_fibre {T T' : Scheme.{0}} {t : T ⟶ Spec (CommRingCat.of ℤ)}
    {t' : T' ⟶ Spec (CommRingCat.of ℤ)} (ψ : SchemeHomOver t' t) {M : RigidifiedLineBundle c ε t}
    (hM : ∀ (k : Type) [Field k] [IsAlgClosed k] (s' : Spec (CommRingCat.of k) ⟶ T'),
      IsAlgEquivZero (fibreAt c t (s' ≫ ψ.1)) (fibreModule c t (s' ≫ ψ.1) M.L)) : FibrewiseAlgEquivZero (M.pullbackAlong ψ) := by
  intro k _ _ s'
  have hψ : pullback.snd c t' ≫ ψ.1 = baseChangeSnd c ψ ≫ pullback.snd c t := by
    simp only [baseChangeSnd, pullback.lift_snd]

  let e : Limits.pullback (pullback.snd c t') s' ⟶ Limits.pullback (pullback.snd c t) (s' ≫ ψ.1) :=
    pullback.map _ _ _ _ (baseChangeSnd c ψ) (𝟙 _) ψ.1 hψ (by simp)
  have he : e ≫ fibreAt c t (s' ≫ ψ.1) = fibreAt c t' s' := by
    simp only [e, fibreAt, pullback.lift_snd, Category.comp_id]
  have hfst : e ≫ pullback.fst (pullback.snd c t) (s' ≫ ψ.1) =
      pullback.fst (pullback.snd c t') s' ≫ baseChangeSnd c ψ := by
    simp only [e, pullback.lift_fst]
  refine IsAlgEquivZero.of_iso ?_ ((hM k s').pullback e he)
  exact (Scheme.Modules.pullbackComp _ _).app M.L ≪≫
    (Scheme.Modules.pullbackCongr hfst).app M.L ≪≫
    ((Scheme.Modules.pullbackComp _ _).app M.L).symm


theorem pic_near (X : DRModelPackage N) (I : X.LegTwoInputV2)
    [LocallyOfFiniteType t] (B : RigidifiedLineBundle (DRModel.toBase N) X.εinf t)
    [IsLocalRing R] {a : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of ℤ)}
    (ψ : SchemeHomOver a t)
    (h : ∀ (k : Type) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ T),
        Set.range ⇑s ⊆ {ψ.1 (closedPoint R)} →
          IsAlgEquivZero (fibreAt (DRModel.toBase N) t s) (fibreModule (DRModel.toBase N) t s B.L)) :
    FibrewiseAlgEquivZero (B.pullbackAlong ψ) := by
  apply along_fibre
  intro k _ _ s
  have hh := ((specializes_closedPoint (s (closedPoint k))).map ψ.1.continuous).mem_open
    (bad_open X I t B) h
  apply hh k (s ≫ ψ.1)
  rintro _ ⟨z,rfl⟩
  rw [Subsingleton.elim z (closedPoint k)]
  exact Set.mem_singleton _

def fixed (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℤ))) c)
    (t : T ⟶ Spec (CommRingCat.of ℤ)) : SchemeHomOver t c :=
  ⟨t ≫ ε.1,by rw [Category.assoc,ε.2,Category.comp_id]⟩

set_option maxHeartbeats 650000 in
theorem near_graph (X : DRModelPackage N) (I : X.LegTwoInputV2)
    [IsSeparated (DRModel.toBase N)]
    (D : RelativePic0Designation ℤ (DRModel.toBase N))
    (hD : RepresentsRelSubPic (DRModel.toBase N) X.εinf (algEquivZeroCut (DRModel.toBase N) X.εinf) D)
    [IsLocalRing R] (a : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of ℤ))
    (w : SchemeHomOver a (DRModel.toBase N))
    (hw : w.1 (closedPoint R) = (a ≫ X.εinf.1) (closedPoint R)) :
    ∃ b : SchemeHomOver a D.toBase, Nonempty ((hD.poincare.pullbackAlong b).L ≅
      graphDiff w (fixed X.εinf a)) := by
  let c := DRModel.toBase N
  let U := X.smoothLocus
  let ε := X.εinf
  let t := U.ι ≫ c
  have : IsProper c := X.isProper
  have : LocallyOfFiniteType t := by unfold t; infer_instance
  let u : SchemeHomOver t c := ⟨U.ι,rfl⟩
  let v := fixed ε t
  have hu : Set.range u.1.base ⊆ (U : Set (DRModel N)) := by
    rintro _ ⟨x,rfl⟩
    exact x.2
  have hv : Set.range v.1.base ⊆ (U : Set (DRModel N)) := by
    rintro _ ⟨x,rfl⟩
    exact X.εinf_mem_smoothLocus ⟨t x,rfl⟩
  have hw' : Set.range w.1.base ⊆ (U : Set (DRModel N)) := by
    rintro _ ⟨x,rfl⟩
    apply ((specializes_closedPoint x).map w.1.continuous).mem_open U.isOpen
    rw [hw]
    exact X.εinf_mem_smoothLocus ⟨a (closedPoint R),rfl⟩
  let j := IsOpenImmersion.lift U.ι w.1 (by rwa [Scheme.Opens.range_ι])
  have hj : j ≫ U.ι = w.1 := IsOpenImmersion.lift_fac _ _ _
  let ψ : SchemeHomOver a t := ⟨j,by unfold t; rw [← Category.assoc,hj,w.2]⟩
  let B := RigidifiedLineBundle.ofInvertible (ε := ε) _ (graph_inv U u v hu hv)
  have hz : FibrewiseAlgEquivZero (B.pullbackAlong ψ) := by
    apply pic_near X I B ψ
    intro k _ _ f hf
    let r := IsOpenImmersion.lift U.ι ε.1 (by rw [Scheme.Opens.range_ι]; exact X.εinf_mem_smoothLocus)
    have hr : r ≫ U.ι = ε.1 := IsOpenImmersion.lift_fac _ _ _
    let g := f ≫ t ≫ r
    have hg : g ≫ u.1 = g ≫ v.1 := by
      change (f ≫ t ≫ r) ≫ U.ι = (f ≫ t ≫ r) ≫ (U.ι ≫ c) ≫ ε.1
      have er : r ≫ U.ι ≫ c = 𝟙 _ := by rw [← Category.assoc,hr,ε.2]
      simp only [Category.assoc,hr]
      rw [← Category.assoc r U.ι, hr,← Category.assoc ε.1 c, ε.2,Category.id_comp]
    have hs : Set.range ⇑g ⊆ {ψ.1 (closedPoint R)} := by
      rintro _ ⟨z,rfl⟩
      apply Set.mem_singleton_iff.mpr
      apply U.ι.isOpenEmbedding.injective
      have eq : f z = ψ.1 (closedPoint R) := hf ⟨z,rfl⟩
      change ((f ≫ t ≫ r) ≫ U.ι) z = (j ≫ U.ι) (closedPoint R)
      rw [hj,hw,Category.assoc,Category.assoc,hr,Scheme.Hom.comp_apply,eq]
      change ((ψ.1 ≫ t) ≫ ε.1) (closedPoint R) = _
      rw [ψ.2]
    exact on_fibre X I t B _ g hs (graph_zero (ε := ε) U u v hu hv g hg) f hf
  obtain ⟨b,⟨e⟩,_⟩ := hD.univ a _ hz
  obtain ⟨i⟩ := local_rigid (ε := ε) _ (graph_inv U u v hu hv) ψ
  obtain ⟨k⟩ := graph_map U u v hu hv ψ
  have hp : overComp u ψ = w := Subtype.ext hj
  have hq : overComp v ψ = fixed ε a := by
    apply Subtype.ext
    change ψ.1 ≫ t ≫ ε.1 = a ≫ ε.1
    rw [← Category.assoc,ψ.2]
  rw [hp,hq] at k
  exact ⟨b,⟨e ≪≫ i ≪≫ k⟩⟩

end CuspDisk.Generic.Fibre
