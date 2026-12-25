import MazurOdd.LocalRegular
/-! Openness across the two strata, including the singular fibre.
Specialized from the final proof in the FLT P2M module opened below,
commit 9e5f05a1, Copyright 2026 Anthropic PBC, Apache-2.0. -/
noncomputable section
namespace CuspDisk.Generic.Fibre
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open NeronModelInfra GoodReductionJacobian ModularCurve AlgebraicGeometry.RelPicard
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve IsLocalRing CuspDisk.Infinity CuspDisk.Neron
open StablePlace MazurDescent CuspDisk.Points CuspDisk.Shrink
open scoped Classical
variable {N p : ℕ} [Fact N.Prime] [Fact p.Prime]

open P2MW.S_AlgebraicGeometry_RelPicard_isLFPSurj_relSubPicPresheaf_algEquivZeroCut_baseChange_of_twoLineDegenerations.AlgebraicGeometry.RelPicard.HeadCut
open P2MW.S_AlgebraicGeometry_RelPicard_isLFPSurj_relSubPicPresheaf_algEquivZeroCut_baseChange_of_twoLineDegenerations.AlgebraicGeometry.RelPicard.HeadTransport

theorem bad_open (X : DRModelPackage N) (I : X.LegTwoInputV2)
    {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of ℤ)) [LocallyOfFiniteType t]
    (B : RigidifiedLineBundle (DRModel.toBase N) X.εinf t) :
    IsOpen {x : T | ∀ (k : Type) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ T),
        Set.range ⇑s ⊆ {x} → IsAlgEquivZero (fibreAt (DRModel.toBase N) t s)
          (fibreModule (DRModel.toBase N) t s B.L)} := by
  let c := DRModel.toBase N
  let U := X.smoothLocus
  let ε := X.εinf
  haveI := X.isProper
  haveI := X.flat
  have good := range_fst_subset_of_smooth_of_hUmax c U (fun W hW => by
    haveI := hW
    exact X.smoothLocus_maximal W (SmoothOfRelativeDimension.smooth 1 _))
    I.hH0 ε X.εinf_mem_smoothLocus
  have hZ := isClosed_badLocus c
  have hZoff : ∀ (k : Type) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of ℤ)),
      s.base (closedPoint k) ∉ badLocus c → Smooth (pullback.snd c s) :=
    fun k _ _ s hs => smooth_snd_of_not_mem_badLocus c s hs
  have hZon : ∀ (k : Type) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of ℤ)),
      s.base (closedPoint k) ∈ badLocus c → ¬ Smooth (pullback.snd c s) :=
    fun k _ _ s hs => not_smooth_snd_of_mem_badLocus c I.hH0 U ε X.εinf_mem_smoothLocus s hs
  exact isOpen_setOf_isAlgEquivZero_fibre_of_twoStrata ℤ c I.𝒱 ε (badLocus c) hZ
    (fun t' _ L' k _ _ s' h 𝒲 => eulerChar_fibre_eq_of_isAlgEquivZero c ε t' L' k s' h 𝒲)
    (fun t' _ L' k _ _ s' hs' 𝒲 hχ =>
      isAlgEquivZero_fibre_of_eulerChar_eq_of_not_mem_badLocus c I.hH0 U ε X.εinf_mem_smoothLocus
        I.hgred t' L' k s' hs' 𝒲 hχ)
    (exists_isOpen_inter_preimage_eq_setOf_isAlgEquivZero_fibre_of_smoothLocus_of_twoLineDegenerations ℤ c
      I.𝒱 I.hH0 U ε X.εinf_mem_smoothLocus good I.hgred I.genus I.hg I.hbadV5
      (badLocus c) hZ hZoff hZon) t B

end CuspDisk.Generic.Fibre
