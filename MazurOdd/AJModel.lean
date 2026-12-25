import MazurOdd.PointSpec
import Theorems.Thm_ModularCurve_nonempty_jZeroNeronIdentityComponentGood
/-! Retain the Abel--Jacobi morphism and the point identification when
constructing the very same integral model. The two assembly proofs below
are adapted from TianyiPeng/fermats-last-theorem, commit 9e5f05a1,
P2M/Sol/S_ModularCurve_nonempty_jZeroNeronIdentityComponentGood{,_of_dRModelPackage_of_ffPin}.lean.
Copyright 2026 Anthropic, PBC. Apache-2.0. See third_party/FLT/NOTICE and third_party/FLT/ATTRIBUTION.md.
The conclusion is strengthened, and a nonzero cuspidal class is used. -/
noncomputable section
namespace CuspDisk.Generic
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open NeronModelInfra GoodReductionJacobian ModularCurve AlgebraicGeometry.RelPicard
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve IsLocalRing CuspDisk.Infinity CuspDisk.Neron
open StablePlace MazurDescent
open P2MW.S_ModularCurve_nonempty_jZeroNeronIdentityComponentGood_of_dRModelPackage_of_ffPin.LEG3Asm
open scoped Classical

structure AJModel (p : ℕ) [Fact p.Prime] where
  J : JZeroNeronIdentityComponent p
  X : CurveModel L (M p)
  β : X.C ⟶ J.G
  base : Pt p
  value : ∀ x : {q : Spec (CommRingCat.of L) ⟶ X.C // q ≫ X.toBase = 𝟙 _},
    asPoint J (x.1 ≫ β) = rational J (difference p (X.pointEquivPlace x) base
      ((Fibre.degree_one _).trans (Fibre.degree_one _).symm))

theorem assemble_model (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (𝔛 : DRModelPackage p) (I : 𝔛.LegTwoInputV2)

    [hneη : Nonempty (Scheme.Opens.toScheme
      ((𝔛.eη ≫ pullback.fst (DRModel.toBase p) (Spec.map (CommRingCat.ofHom (algebraMap ℤ (AlgebraicClosure ℚ))))) ⁻¹ᵁ
        ((TwoChartIntegralModel.ιFin ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p)) ''ᵁ ⊤)))]
    (hMη : ∀ a : ↥(TwoChartIntegralModel.chartAlgFin ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p)),
      ((𝔛.Mη.ffEquiv.symm
          (𝔛.Mη.C.germToFunctionField
            ((𝔛.eη ≫ pullback.fst (DRModel.toBase p) (Spec.map (CommRingCat.ofHom (algebraMap ℤ (AlgebraicClosure ℚ))))) ⁻¹ᵁ
              ((TwoChartIntegralModel.ιFin ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p)) ''ᵁ ⊤))
            (((𝔛.eη ≫ pullback.fst (DRModel.toBase p) (Spec.map (CommRingCat.ofHom (algebraMap ℤ (AlgebraicClosure ℚ))))).app
                ((TwoChartIntegralModel.ιFin ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p)) ''ᵁ ⊤)).hom
              (((TwoChartIntegralModel.ιFin ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p)).appIso ⊤).inv
                ((Scheme.ΓSpecIso (CommRingCat.of
                  ↥(TwoChartIntegralModel.chartAlgFin ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p)))).inv a))))
          : ↥(modularFunctionFieldBar p)) : LaurentSeries (AlgebraicClosure ℚ)) =
        coeffEmb (AlgebraicClosure ℚ) ((a : ↥(modularFunctionFieldFull p)) : LaurentSeries ℚ))
    (D : RelativePic0Designation ℤ (DRModel.toBase p))
    (hD : RepresentsRelSubPic (DRModel.toBase p) 𝔛.εinf (algEquivZeroCut (DRModel.toBase p) 𝔛.εinf) D)
    (hsm : Smooth D.toBase) (hsep : IsSeparated D.toBase) (hqc : QuasiCompact D.toBase)
    (hsurj : Surjective D.toBase) (hconn : GeometricallyConnected D.toBase) :
    Nonempty (AJModel p) := by
  classical
  haveI := 𝔛.isProper
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  haveI := ModularCurve.isCurveOver_modularFunctionFieldBar p
  haveI := hsm; haveI := hsep

  obtain ⟨h', ajQ, aj, εbar, pts, hcomm, hlft, hpre, hadd, hgal, hproper, hP, hajε, haj, hk₀, haj_over,
      hεbar, hεbar_aj, hpts_aj⟩ :=
    ModularCurve.exists_abelJacobi_pts_relativeGroupLaw_of_dRModelPackage_of_representsRelSubPic
      p 𝔛 I.toLegTwoInput D hD hsm hconn
  haveI := hlft

  obtain ⟨hflat, hsurjn, _hlqf⟩ :=
    AlgebraicGeometry.RelPicard.nsmul_flat_surjective_locallyQuasiFinite_of_representsRelSubPic_of_locallyQuasiFinite_primePow
      p (DRModel.toBase p) 𝔛.εinf D hD hsm hconn (hA_of_htors p 𝔛 D hD I hcomm)
      (hB_inFile p 𝔛 D hD hsm hconn h' ajQ aj εbar pts hcomm hpre hadd hgal hproper hP hajε haj hk₀ haj_over hεbar hεbar_aj hpts_aj)

  obtain ⟨A, hA⟩ := ValuationSubring.exists_liesOverPrime_algebraicClosure_rat ⟨p, Fact.out⟩
  obtain ⟨Φ, _, _, comp, hkill, hext⟩ :=
    ModularCurve.exists_componentHom_extension_of_dRModelPackage_of_abelJacobi_of_ffPin p hp 𝔛 I hMη D hD hsm hsep hqc hsurj hconn
      h' ajQ aj εbar pts hadd hgal hproper hP hajε haj hk₀ haj_over hεbar hεbar_aj hpts_aj A hA
  have hfin := ModularCurve.finiteIndex_closure_range_sections_addSubgroupOf_fixedPoints_of_compMap
      p D.toBase pts hgal hproper A hA Φ comp (fun x _ hc => hext x hc)

  have hviAt : ∀ (A' : ValuationSubring (AlgebraicClosure ℚ)), A'.LiesOverPrime p → ∀ m : ℕ, ¬ p ∣ m →
      {x : JZero p | x ∈ jZeroTorsion p m ∧
          ∃ s : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap ℤ ↥A'))) D.toBase,
            (pts x).1 = Spec.map (CommRingCat.ofHom A'.subtype) ≫ s.1}
        = (jZeroToricTorsion p A' m : Set (JZero p)) := by
    intro A' hA' m hm
    obtain ⟨Φ', _, _, comp', hkill', hext'⟩ :=
      ModularCurve.exists_componentHom_extension_of_dRModelPackage_of_abelJacobi_of_ffPin p hp 𝔛 I hMη D hD hsm hsep hqc hsurj hconn
      h' ajQ aj εbar pts hadd hgal hproper hP hajε haj hk₀ haj_over hεbar hεbar_aj hpts_aj A' hA'
    exact ModularCurve.setOf_mem_jZeroTorsion_and_exists_schemeHomOver_eq_coe_jZeroToricTorsion p D.toBase (Lcan p 𝔛 D hD) hcomm
      hflat hsurjn (hlfp_of_locallyOfFiniteType p 𝔛 D hD) pts hadd hgal A' hA' (hExt_of_T31 p D pts A' comp' hkill' hext') m hm
  have hvi := hviAt A hA
  have hk₀' := hk₀
  obtain ⟨k₀, hk₀fst, hk₀snd, haj_eq⟩ := hk₀'
  have hC1 := ModularCurve.forall_exists_schemeHomOver_baseChange_rat_isHom_pts_smul_of_dRModelPackage p 𝔛 D hD hsm hconn
      h' ajQ aj εbar pts hcomm hadd hproper hP hajε haj k₀ hk₀fst hk₀snd haj_eq haj_over hεbar hεbar_aj hpts_aj
  have hhecke := ModularCurve.exists_heckeEndomorphism_of_dRModelPackage_of_representsRelSubPic p 𝔛 D hD hsm hsep hqc hconn
      hcomm hlft hpre pts hadd hflat hsurjn A hA hvi (ModularCurve.DRModelPackage.exists_schemeNsmul_eq_one_residueField_point p 𝔛 I.toLegTwoInput D hD A hA) (fun {R} _ _ _ K _ _ _ {G H} g h _ _ _ _ _ η hη hirr _ φK hφK Dset hDs hDη hpts =>
        AlgebraicGeometry.Scheme.exists_opens_extension_of_pointwise_extension_dense K g h η hη hirr φK hφK Dset hDs hDη hpts) hC1
      (fun ℓ _ hℓp φη => NeronModelInfra.exists_extension_baseChange_ratLocalizedAt_of_genericFibre p ℓ hℓp D.toBase
        (Lcan p 𝔛 D hD) hpre hproper φη)
  let J : JZeroNeronIdentityComponent p := {
    G := D.P
    g := D.toBase
    L := Lcan p 𝔛 D hD
    pts := pts
    comm := hcomm
    smooth := hsm
    separated := hsep
    locallyOfFiniteType := hlft
    quasiCompact := hqc
    surjective := hsurj
    fibre_preconnected := hpre
    pts_add := hadd
    pts_galois := hgal
    hecke := hhecke
    nsmul_flat := hflat
    nsmul_surjective := hsurjn
    sections_finiteIndex := hfin
    torsion_over_p := hviAt
    proper_away := hproper
    }
  refine ⟨⟨J,𝔛.Mη,aj,𝔛.Mη.pointEquivPlace εbar,?_⟩⟩
  intro x
  obtain ⟨Dv,hDv,he⟩ := hpts_aj x
  have hc : difference p (𝔛.Mη.pointEquivPlace x) (𝔛.Mη.pointEquivPlace εbar)
      ((Fibre.degree_one _).trans (Fibre.degree_one _).symm) = Pic0.mk Dv :=
    congrArg Pic0.mk (Subtype.ext hDv.symm)
  rw [hc]
  exact RelativeGroupLaw.AlgPoints.ext (Subtype.ext he.symm)

theorem model_exists (p : ℕ) [Fact p.Prime] (hn : p = 11 ∨ 17 ≤ p) : Nonempty (AJModel p) := by
  classical
  have h : ¬ Subsingleton (JZero p) := fun h =>
    cuspidalClass_ne_zero p (by simp; omega) (h.elim _ _)
  have hp : 5 ≤ p := by omega
  obtain ⟨𝔛, hneη, hMη⟩ := ModularCurve.exists_dRModelPackage_ffPin p hp
  haveI := hneη
  obtain ⟨I⟩ := ModularCurve.nonempty_legTwoInputV2 p hp (not_subsingleton_iff_nontrivial.mp h) 𝔛
  haveI := 𝔛.isProper; haveI := 𝔛.flat
  obtain ⟨D, ⟨hD⟩, hsm, hsep, hqc, hsurj, hconn⟩ :=
    AlgebraicGeometry.RelPicard.exists_representsRelSubPic_algEquivZeroCut_of_smoothLocus_of_twoLineDegenerations
      ℤ (DRModel.toBase p) I.𝒱 I.hH0 𝔛.smoothLocus
      (fun W hW => by haveI := hW; exact 𝔛.smoothLocus_maximal W (SmoothOfRelativeDimension.smooth 1 _))
      I.hcov 𝔛.εinf 𝔛.εinf_mem_smoothLocus
      I.hfib I.hgred I.genus I.hg I.hpool I.hbadV5
  exact assemble_model p hp 𝔛 I hMη D hD
    hsm hsep hqc hsurj hconn

end CuspDisk.Generic
