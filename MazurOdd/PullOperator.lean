import MazurOdd.Covector
/-! Change affine neighbourhood after applying an integral Hecke endomorphism.
No common Hecke-stable affine open is assumed. -/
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
variable {t : HeckeAlg}

theorem smaller (V : J.G.Opens) (hV :
    (AlgPoints.toPoint (0 : Pts J.comm ℤ_[p])).1 (IsLocalRing.closedPoint ℤ_[p]) ∈ V) :
    ∃ B : Chart J.comm p, Set.range B.j ⊆ V := by
  let z : V := ⟨_,hV⟩
  let i := V.toScheme.affineCover.idx z
  let U := V.toScheme.affineCover.X i
  let S := Γ(U, ⊤)
  let k : Spec (CommRingCat.of S) ⟶ V.toScheme :=
    U.isoSpec.inv ≫ V.toScheme.affineCover.f i
  let j := k ≫ V.ι
  have hk : z ∈ Set.range k := by
    obtain ⟨y,hy⟩ := V.toScheme.affineCover.covers z
    refine ⟨U.isoSpec.hom y,?_⟩
    rw [← Scheme.Hom.comp_apply]
    simp only [k,← Category.assoc,Iso.hom_inv_id,Category.id_comp]
    exact hy
  let : IsOpenImmersion k := by
    exact (inferInstance : IsOpenImmersion (U.isoSpec.inv ≫ V.toScheme.affineCover.f i))
  let : IsOpenImmersion j := by unfold j; infer_instance
  obtain ⟨e,he⟩ := lift_of_closed j (0 : Pts J.comm ℤ_[p]) (by
    obtain ⟨y,hy⟩ := hk
    exact ⟨y,by rw [Scheme.Hom.comp_apply,hy];rfl⟩)
  refine ⟨⟨CommRingCat.of S,j,e,he⟩,?_⟩
  rintro _ ⟨y,rfl⟩
  exact (k y).2

theorem shrink_for (T : Operator J t) (C : Chart J.comm p) :
    ∃ (B : Chart J.comm p) (φ : C.R →+* B.R),
      Spec.map (CommRingCat.ofHom φ) ≫ C.j = B.j ≫ T.φ.1 := by
  let V := T.φ.1 ⁻¹ᵁ C.j.opensRange
  have hi : (AlgPoints.toPoint (0 : Pts J.comm ℤ_[p])).1 ≫ T.φ.1 =
      Spec.map (CommRingCat.ofHom C.e) ≫ C.j :=
    congrArg (fun x => (AlgPoints.toPoint x).1)
      ((map_zero (T.action (A := ℤ_[p]))).trans C.unit.symm)
  obtain ⟨B,hB⟩ := smaller (J := J) (p := p) V (by
    refine ⟨(Spec.map (CommRingCat.ofHom C.e)) (IsLocalRing.closedPoint ℤ_[p]),?_⟩
    rw [← Scheme.Hom.comp_apply,← hi,Scheme.Hom.comp_apply])
  have hh : Set.range (B.j ≫ T.φ.1) ⊆ Set.range C.j := by
    rintro _ ⟨x,rfl⟩
    exact hB ⟨x,rfl⟩
  let k := IsOpenImmersion.lift C.j (B.j ≫ T.φ.1) hh
  refine ⟨B,(Spec.preimage k).hom,?_⟩
  change Spec.map (Spec.preimage k) ≫ _ = _
  rw [Spec.map_preimage]
  exact IsOpenImmersion.lift_fac C.j _ hh

theorem tangent_natural (T : Operator J t) (y : Y J) :
    tangent (T.action y) = T.action (tangent y) := by
  rw [tangent,tangent,T.natural,T.natural,map_sub]

theorem test_comp (T : Operator J t) (s : Test J p) :
    ∃ z : Test J p, (covector s).comp T.action = covector z := by
  obtain ⟨C,r⟩ := s
  obtain ⟨B,φ,hφ⟩ := shrink_for T C
  refine ⟨⟨B,φ r⟩,AddMonoidHom.ext ?_⟩
  intro y
  have he : coord C (T.action y) = (coord B y).comp φ := by
    apply inj C.j (hc := J.comm)
    rw [coord_pt,tangent_natural,← coord_pt B y]
    refine AlgPoints.ext (Subtype.ext ?_)
    change (Spec.map (CommRingCat.ofHom (coord B y)) ≫ B.j) ≫ T.φ.1 =
      Spec.map (CommRingCat.ofHom ((coord B y).comp φ)) ≫ C.j
    rw [Category.assoc,← hφ,CommRingCat.ofHom_comp,Spec.map_comp,Category.assoc]
  change form (coord C (T.action y) r).snd = form (coord B y (φ r)).snd
  rw [he]
  rfl

theorem space_comp (T : Operator J t) {w : W J} (hw : w ∈ space J p) :
    w.comp T.action ∈ space J p := by
  unfold space at hw
  induction hw using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨s,rfl⟩ := hu
    obtain ⟨z,hz⟩ := test_comp T s
    rw [hz]
    exact Submodule.subset_span (Set.mem_range_self z)
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul a b _ hb => exact Submodule.smul_mem _ a hb

end CuspDisk.Generic
