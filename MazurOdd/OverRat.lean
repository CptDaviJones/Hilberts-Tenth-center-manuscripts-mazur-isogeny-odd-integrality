import MazurOdd.BaseGraph
import MazurOdd.DescendGraph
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

set_option maxHeartbeats 600000
theorem rat_spec_unique [CharZero K] (f : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of ℚ)) :
    f = specMap ℚ K := by
  rw [← Spec.map_preimage f]
  apply congrArg Spec.map
  ext1
  exact Subsingleton.elim _ _

theorem over_rat {X : Scheme.{0}} (cX : X ⟶ Spec (CommRingCat.of ℤ)) [IsSeparated cX]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℤ))) cX)
    (D : RelativePic0Designation ℤ cX) (hrep : RepresentsRelSubPic cX ε (algEquivZeroCut cX ε) D)
    [CharZero K]
    (hDL : RepresentsRelSubPic (baseChange ℤ cX ℚ) (sectionBaseChange ℚ ε)
      (algEquivZeroCut (baseChange ℤ cX ℚ) (sectionBaseChange ℚ ε)) (D.baseChange ℚ))
    (hPL : Nonempty (hDL.poincare.L ≅ (BaseChange.ofR cX ε ℚ
      (hrep.poincare.pullbackAlong ⟨pullback.fst D.toBase (specMap ℤ ℚ), pullback.condition⟩)).L))
    (ajL : SchemeHomOver (baseChange ℤ cX ℚ) (D.baseChange ℚ).toBase)
    (hajL : ∀ (x : SchemeHomOver (specMap ℚ K) (baseChange ℤ cX ℚ)),
      Nonempty ((hDL.poincare.pullbackAlong
          ⟨x.1 ≫ ajL.1, (Category.assoc _ _ _).trans ((congrArg (x.1 ≫ ·) ajL.2).trans x.2)⟩).L ≅
        (RelEffCartierDiv.ofPoint (baseChange ℤ cX ℚ) x.1 x.2).lineBundle ⊗
          (RelEffCartierDiv.ofPoint (baseChange ℤ cX ℚ) (specMap ℚ K ≫ (sectionBaseChange ℚ ε).1)
            ((Category.assoc _ _ _).trans ((congrArg (specMap ℚ K ≫ ·) (sectionBaseChange ℚ ε).2).trans
              (Category.comp_id _)))).idealModule))
    (w : SchemeHomOver (specMap ℤ K) cX)
    (x : Spec (CommRingCat.of K) ⟶ pullback cX (specMap ℤ ℚ))
    (hx : x ≫ pullback.fst _ _ = w.1)
    (G : SchemeHomOver (specMap ℤ K) D.toBase) (hG : G.1 = x ≫ ajL.1 ≫ pullback.fst D.toBase (specMap ℤ ℚ))
    (U : X.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ cX)]
    (hw : Set.range w.1.base ⊆ (U : Set X)) (hε : Set.range ε.1.base ⊆ (U : Set X)) :
    Nonempty ((hrep.poincare.pullbackAlong G).L ≅ graphDiff w (fixed ε (specMap ℤ K))) := by
  have hc : specMap ℚ K ≫ specMap ℤ ℚ = specMap ℤ K := specZIsTerminal.hom_ext _ _
  let kL : pullback cX (specMap ℤ K) ⟶ pullback cX (specMap ℤ ℚ) :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ specMap ℚ K)
      (by rw [Category.assoc,hc,pullback.condition])
  have h1 : kL ≫ pullback.fst cX (specMap ℤ ℚ) = pullback.fst cX (specMap ℤ K) := pullback.lift_fst _ _ _
  have h2 : kL ≫ pullback.snd cX (specMap ℤ ℚ) = pullback.snd cX (specMap ℤ K) ≫ specMap ℚ K :=
    pullback.lift_snd _ _ _
  let P : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) (baseChange ℤ cX K) :=
    ⟨graphOver cX w.1 w.2,graphOver_snd _ _ _⟩
  have hp : P.1 ≫ kL = x := by
    apply pullback.hom_ext
    · rw [Category.assoc,h1,hx]
      exact graphOver_fst cX w.1 w.2
    · exact (rat_spec_unique _).trans (rat_spec_unique _).symm
  have hg : G.1 = P.1 ≫ kL ≫ ajL.1 ≫ pullback.fst D.toBase (specMap ℤ ℚ) := by
    rw [← Category.assoc,hp,hG]
  let v := fixed ε (specMap ℤ K)
  have he : graphOver cX v.1 v.2 = (sectionBaseChange K ε).1 := by
    apply pullback.hom_ext
    · rw [graphOver_fst,sectionBaseChange_coe_fst]
      rfl
    · rw [graphOver_snd,sectionBaseChange_coe_snd]
  exact descend_graph cX ε D hrep ℚ K hDL hPL ajL hajL kL h1 h2 P G hg w rfl v he
    (RelEffCartierDiv.isInvertible_I_ofPoint_of_range_subset cX U _ w.1 w.2 hw)
    (RelEffCartierDiv.isInvertible_I_ofPoint_of_range_subset cX U _ v.1 v.2
      (by rintro _ ⟨z,rfl⟩; exact hε ⟨specMap ℤ K z,rfl⟩))

end CuspDisk.Generic.Fibre
