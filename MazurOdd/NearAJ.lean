import MazurOdd.OverRat
import MazurOdd.GraphNatural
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

set_option maxHeartbeats 650000

theorem near_aj (X : DRModelPackage N) (I : X.LegTwoInputV2)
    [IsSeparated (DRModel.toBase N)]
    (D : RelativePic0Designation ℤ (DRModel.toBase N))
    (hD : RepresentsRelSubPic (DRModel.toBase N) X.εinf (algEquivZeroCut (DRModel.toBase N) X.εinf) D)
    [CharZero K]
    (hDL : RepresentsRelSubPic (baseChange ℤ (DRModel.toBase N) ℚ) (sectionBaseChange ℚ X.εinf)
      (algEquivZeroCut (baseChange ℤ (DRModel.toBase N) ℚ) (sectionBaseChange ℚ X.εinf)) (D.baseChange ℚ))
    (hPL : Nonempty (hDL.poincare.L ≅ (BaseChange.ofR (DRModel.toBase N) X.εinf ℚ
      (hD.poincare.pullbackAlong ⟨pullback.fst D.toBase (specMap ℤ ℚ), pullback.condition⟩)).L))
    (ajL : SchemeHomOver (baseChange ℤ (DRModel.toBase N) ℚ) (D.baseChange ℚ).toBase)
    (hajL : ∀ (x : SchemeHomOver (specMap ℚ K) (baseChange ℤ (DRModel.toBase N) ℚ)),
      Nonempty ((hDL.poincare.pullbackAlong
          ⟨x.1 ≫ ajL.1, (Category.assoc _ _ _).trans ((congrArg (x.1 ≫ ·) ajL.2).trans x.2)⟩).L ≅
        (RelEffCartierDiv.ofPoint (baseChange ℤ (DRModel.toBase N) ℚ) x.1 x.2).lineBundle ⊗
          (RelEffCartierDiv.ofPoint (baseChange ℤ (DRModel.toBase N) ℚ) (specMap ℚ K ≫ (sectionBaseChange ℚ X.εinf).1)
            ((Category.assoc _ _ _).trans ((congrArg (specMap ℚ K ≫ ·) (sectionBaseChange ℚ X.εinf).2).trans
              (Category.comp_id _)))).idealModule))
    [IsLocalRing R] (a : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of ℤ))
    (w : SchemeHomOver a (DRModel.toBase N))
    (hw : w.1 (closedPoint R) = (a ≫ X.εinf.1) (closedPoint R))
    (i : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
    (x : Spec (CommRingCat.of K) ⟶ pullback (DRModel.toBase N) (specMap ℤ ℚ))
    (hx : x ≫ pullback.fst _ _ = i ≫ w.1) :
    ∃ b : Spec (CommRingCat.of R) ⟶ D.P,
      i ≫ b = x ≫ ajL.1 ≫ pullback.fst D.toBase (specMap ℤ ℚ) := by
  obtain ⟨b,hb⟩ := near_graph X I D hD a w hw
  let ψ : SchemeHomOver (specMap ℤ K) a := ⟨i,specZIsTerminal.hom_ext _ _⟩
  let G : SchemeHomOver (specMap ℤ K) D.toBase :=
    ⟨x ≫ ajL.1 ≫ pullback.fst D.toBase (specMap ℤ ℚ),specZIsTerminal.hom_ext _ _⟩
  have hh := near_smooth X w hw
  have hv : Set.range (overComp w ψ).1.base ⊆ (X.smoothLocus : Set (DRModel N)) := by
    rintro _ ⟨z,rfl⟩
    exact hh ⟨i z,rfl⟩
  obtain ⟨e⟩ := over_graph (D := D) X.smoothLocus hD.poincare b w hh X.εinf_mem_smoothLocus hb ψ
  obtain ⟨e'⟩ := over_rat _ _ D hD hDL hPL ajL hajL (overComp w ψ) x hx G rfl
    X.smoothLocus hv X.εinf_mem_smoothLocus
  have he := hD.ext_of_iso _ (overComp b ψ) G ⟨e ≪≫ e'.symm⟩
  exact ⟨b.1, congrArg Subtype.val he⟩

end CuspDisk.Generic.Fibre
