import MazurOdd.GraphPair
import Theorems.Thm_AlgebraicGeometry_RelPicard_nonempty_poincare_pullbackAlong_iso_lineBundle_tensor_idealModule_of_abelJacobi_baseChange
/-! Base changing the rational Abel-Jacobi pin back to the original
integral curve. Adapted from
P2M/Sol/S_AlgebraicGeometry_RelPicard_nonempty_poincare_pullbackAlong_iso_lineBundle_tensor_idealModule_of_abelJacobi_baseChange.lean
TianyiPeng/fermats-last-theorem 9e5f05a1, Copyright 2026 Anthropic PBC, Apache-2.0.
We compare on the original pullback instead of an iterated fibre. -/
noncomputable section
namespace CuspDisk.Generic.Fibre
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open NeronModelInfra GoodReductionJacobian ModularCurve AlgebraicGeometry.RelPicard
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve IsLocalRing CuspDisk.Infinity CuspDisk.Neron
open StablePlace MazurDescent CuspDisk.Points CuspDisk.Shrink
open scoped Classical
variable {N p : ℕ} [Fact N.Prime] [Fact p.Prime]
open P2MW.S_AlgebraicGeometry_RelPicard_nonempty_poincare_pullbackAlong_iso_lineBundle_tensor_idealModule_of_abelJacobi_baseChange.K6H6
open AlgebraicGeometry.Scheme.IdealSheafData
set_option maxHeartbeats 650000

theorem descend_graph
    {R : Type} [CommRing R] {X : Scheme.{0}} (cX : X ⟶ Spec (CommRingCat.of R)) [IsSeparated cX]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) cX)
    (D : RelativePic0Designation R cX) (hrep : RepresentsRelSubPic cX ε (algEquivZeroCut cX ε) D)
    (L' : Type) [CommRing L'] [Algebra R L'] (k' : Type) [Field k'] [Algebra R k'] [Algebra L' k'] [IsScalarTower R L' k']
    (hDL : RepresentsRelSubPic (baseChange R cX L') (sectionBaseChange L' ε)
      (algEquivZeroCut (baseChange R cX L') (sectionBaseChange L' ε)) (D.baseChange L'))
    (hPL : Nonempty (hDL.poincare.L ≅ (BaseChange.ofR cX ε L'
      (hrep.poincare.pullbackAlong ⟨pullback.fst D.toBase (specMap R L'), pullback.condition⟩)).L))
    (ajL : SchemeHomOver (baseChange R cX L') (D.baseChange L').toBase)
    (hajL : ∀ (x : SchemeHomOver (specMap L' k') (baseChange R cX L')),
      Nonempty ((hDL.poincare.pullbackAlong
          ⟨x.1 ≫ ajL.1, (Category.assoc _ _ _).trans ((congrArg (x.1 ≫ ·) ajL.2).trans x.2)⟩).L ≅
        (RelEffCartierDiv.ofPoint (baseChange R cX L') x.1 x.2).lineBundle ⊗
          (RelEffCartierDiv.ofPoint (baseChange R cX L') (specMap L' k' ≫ (sectionBaseChange L' ε).1)
            ((Category.assoc _ _ _).trans ((congrArg (specMap L' k' ≫ ·) (sectionBaseChange L' ε).2).trans
              (Category.comp_id _)))).idealModule))
    (kL : pullback cX (specMap R k') ⟶ pullback cX (specMap R L'))
    (hkL₁ : kL ≫ pullback.fst _ _ = pullback.fst _ _) (hkL₂ : kL ≫ pullback.snd _ _ = pullback.snd _ _ ≫ specMap L' k')
    (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of k'))) (baseChange R cX k'))
    (G : SchemeHomOver (specMap R k') D.toBase) (hG : G.1 = P.1 ≫ kL ≫ ajL.1 ≫ pullback.fst D.toBase (specMap R L'))

    (w : SchemeHomOver (specMap R k') cX)
    (hw : graphOver cX w.1 w.2 = P.1)
    (v : SchemeHomOver (specMap R k') cX)
    (hv : graphOver cX v.1 v.2 = (sectionBaseChange k' ε).1)
    (hIP : (RelEffCartierDiv.ofPoint cX w.1 w.2).I.IsInvertible)
    (hIε : (RelEffCartierDiv.ofPoint cX v.1 v.2).I.IsInvertible) :
    Nonempty ((hrep.poincare.pullbackAlong G).L ≅
      (RelEffCartierDiv.ofPoint cX w.1 w.2).lineBundle ⊗ (RelEffCartierDiv.ofPoint cX v.1 v.2).idealModule) := by
  have hRLQ : specMap L' k' ≫ specMap R L' = specMap R k' := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

  obtain ⟨μ, hμ_def⟩ : ∃ μ : pullback cX (specMap R k') ⟶ pullback (baseChange R cX L') (specMap L' k'),
      μ = (pullback.congrHom rfl hRLQ).inv ≫ (pullbackLeftPullbackSndIso cX (specMap R L') (specMap L' k')).inv := ⟨_, rfl⟩
  haveI hμiso : IsIso μ := by rw [hμ_def]; infer_instance
  have hμ₂ : μ ≫ pullback.snd (baseChange R cX L') (specMap L' k') = pullback.snd cX (specMap R k') := by
    rw [hμ_def]
    simp only [Category.assoc, pullbackLeftPullbackSndIso_inv_snd_snd, pullback.congrHom_inv, pullback.lift_snd, Category.comp_id]
  have hμ₁ : μ ≫ pullback.fst (baseChange R cX L') (specMap L' k') = kL := by
    rw [hμ_def]
    apply pullback.hom_ext
    · rw [hkL₁]
      simp only [Category.assoc, pullbackLeftPullbackSndIso_inv_fst, pullback.congrHom_inv, pullback.lift_fst, Category.comp_id]
    · rw [hkL₂]
      simp only [Category.assoc, pullbackLeftPullbackSndIso_inv_fst_snd, pullback.congrHom_inv, pullback.lift_snd_assoc, Category.comp_id]
  have hμ₂b : μ ≫ pullback.snd (baseChange R cX L') (specMap L' k') = baseChange R cX k' := hμ₂
  have hμ₁' : ∀ {Z : Scheme.{0}} (h : _ ⟶ Z), μ ≫ pullback.fst (baseChange R cX L') (specMap L' k') ≫ h = kL ≫ h := fun h => by
    rw [← Category.assoc, hμ₁]
  have hμ₂' : ∀ {Z : Scheme.{0}} (h : _ ⟶ Z), μ ≫ pullback.snd (baseChange R cX L') (specMap L' k') ≫ h = pullback.snd cX (specMap R k') ≫ h := fun h => by
    rw [← Category.assoc, hμ₂]

  have hxL : (P.1 ≫ kL) ≫ baseChange R cX L' = specMap L' k' := by
    rw [Category.assoc]
    change P.1 ≫ kL ≫ pullback.snd _ _ = _
    rw [hkL₂, ← Category.assoc]
    change (P.1 ≫ baseChange R cX k') ≫ _ = _
    rw [P.2, Category.id_comp]
  let xL : SchemeHomOver (specMap L' k') (baseChange R cX L') := ⟨P.1 ≫ kL, hxL⟩
  obtain ⟨eaj⟩ := hajL xL

  let āL : SchemeHomOver ((D.baseChange L').toBase ≫ specMap R L') D.toBase := ⟨pullback.fst D.toBase (specMap R L'), pullback.condition⟩
  let xaj : SchemeHomOver (specMap L' k') (D.baseChange L').toBase :=
    ⟨xL.1 ≫ ajL.1, (Category.assoc _ _ _).trans ((congrArg (xL.1 ≫ ·) ajL.2).trans xL.2)⟩
  have e3 : (hDL.poincare.pullbackAlong xaj).L ≅
      (Scheme.Modules.pullback (baseChangeSnd (baseChange R cX L') xaj ≫ (BaseChange.κ cX L' (D.baseChange L').toBase).hom ≫ baseChangeSnd cX āL)).obj hrep.poincare.L :=
    (Scheme.Modules.pullback (baseChangeSnd (baseChange R cX L') xaj)).mapIso hPL.some ≪≫
      (Scheme.Modules.pullback (baseChangeSnd (baseChange R cX L') xaj)).mapIso
        ((Scheme.Modules.pullbackComp (BaseChange.κ cX L' (D.baseChange L').toBase).hom (baseChangeSnd cX āL)).app hrep.poincare.L) ≪≫
      (Scheme.Modules.pullbackComp _ _).app hrep.poincare.L

  have hGeq : baseChangeSnd cX G =
      μ ≫ (baseChangeSnd (baseChange R cX L') xaj ≫ (BaseChange.κ cX L' (D.baseChange L').toBase).hom ≫ baseChangeSnd cX āL) := by
    apply pullback.hom_ext
    · have hb : ∀ {Z : Scheme.{0}} (h : _ ⟶ Z), baseChangeSnd (baseChange R cX L') xaj ≫ pullback.fst (baseChange R cX L') (D.baseChange L').toBase ≫ h =
          pullback.fst (baseChange R cX L') (specMap L' k') ≫ h := fun h => by rw [← Category.assoc, BaseChange.baseChangeSnd_fst']
      rw [BaseChange.baseChangeSnd_fst']
      simp only [Category.assoc]
      rw [BaseChange.baseChangeSnd_fst', BaseChange.κ_hom_fst, hb, hμ₁', hkL₁]
    · have hb : ∀ {Z : Scheme.{0}} (h : _ ⟶ Z), baseChangeSnd (baseChange R cX L') xaj ≫ pullback.snd (baseChange R cX L') (D.baseChange L').toBase ≫ h =
          (pullback.snd (baseChange R cX L') (specMap L' k') ≫ xaj.1) ≫ h := fun h => by rw [← Category.assoc, BaseChange.baseChangeSnd_snd']
      have hc : ∀ {Z : Scheme.{0}} (h : _ ⟶ Z), (BaseChange.κ cX L' (D.baseChange L').toBase).hom ≫ pullback.snd cX ((D.baseChange L').toBase ≫ specMap R L') ≫ h =
          pullback.snd (baseChange R cX L') (D.baseChange L').toBase ≫ h := fun h => by rw [← Category.assoc, BaseChange.κ_hom_snd]
      rw [BaseChange.baseChangeSnd_snd']
      simp only [Category.assoc]
      rw [BaseChange.baseChangeSnd_snd', hc, hb]
      simp only [Category.assoc]
      rw [hμ₂', hG]
      simp only [xaj, xL, āL, Category.assoc]
  have e4 : (hrep.poincare.pullbackAlong G).L ≅ (Scheme.Modules.pullback μ).obj (hDL.poincare.pullbackAlong xaj).L :=
    (Scheme.Modules.pullbackCongr hGeq).app hrep.poincare.L ≪≫
      ((Scheme.Modules.pullbackComp μ _).app hrep.poincare.L).symm ≪≫ (Scheme.Modules.pullback μ).mapIso e3.symm


  have hgrP : graphOver cX w.1 w.2 ≫ μ = graphOver (baseChange R cX L') xL.1 xL.2 := by
    apply pullback.hom_ext
    · rw [Category.assoc,hμ₁,hw]
      exact (graphOver_fst _ _ _).symm
    · rw [Category.assoc,hμ₂,graphOver_snd,graphOver_snd]
  have hεkL : (sectionBaseChange k' ε).1 ≫ kL = specMap L' k' ≫ (sectionBaseChange L' ε).1 := by
    apply pullback.hom_ext
    · rw [Category.assoc, hkL₁, sectionBaseChange_coe_fst, Category.assoc, sectionBaseChange_coe_fst, ← Category.assoc, hRLQ]
    · rw [Category.assoc, hkL₂, ← Category.assoc, sectionBaseChange_coe_snd, Category.assoc, sectionBaseChange_coe_snd,
        Category.id_comp, Category.comp_id]

  have hgrε : graphOver cX v.1 v.2 ≫ μ =
      graphOver (baseChange R cX L') (specMap L' k' ≫ (sectionBaseChange L' ε).1)
        ((Category.assoc _ _ _).trans ((congrArg (specMap L' k' ≫ ·) (sectionBaseChange L' ε).2).trans (Category.comp_id _))) := by
    apply pullback.hom_ext
    · rw [Category.assoc,hμ₁,hv,hεkL,graphOver_fst]
    · rw [Category.assoc,hμ₂,graphOver_snd,graphOver_snd]
  have hcx : (RelEffCartierDiv.ofPoint (baseChange R cX L') xL.1 xL.2).I.comap μ =
      (RelEffCartierDiv.ofPoint cX w.1 w.2).I := by
    change (graphOver _ _ _).ker.comap _ = (graphOver _ _ _).ker
    rw [← hgrP]
    exact ker_comp_comap_of_isIso' _ _
  have hcε : (RelEffCartierDiv.ofPoint (baseChange R cX L') (specMap L' k' ≫ (sectionBaseChange L' ε).1)
        ((Category.assoc _ _ _).trans ((congrArg (specMap L' k' ≫ ·) (sectionBaseChange L' ε).2).trans (Category.comp_id _)))).I.comap
        μ =
      (RelEffCartierDiv.ofPoint cX v.1 v.2).I := by
    change (graphOver _ _ _).ker.comap _ = (graphOver _ _ _).ker
    rw [← hgrε]
    exact ker_comp_comap_of_isIso' _ _
  have hback : ∀ I : (pullback (baseChange R cX L') (specMap L' k')).IdealSheafData,
      I = (I.comap μ).comap (inv μ) := by
    intro I
    rw [← comap_comp, IsIso.inv_hom_id, comap_id]
  have hIxL : (RelEffCartierDiv.ofPoint (baseChange R cX L') xL.1 xL.2).I.IsInvertible := by
    rw [hback (RelEffCartierDiv.ofPoint (baseChange R cX L') xL.1 xL.2).I, hcx]
    exact hIP.comap_of_isOpenImmersion _
  have hIεL : (RelEffCartierDiv.ofPoint (baseChange R cX L') (specMap L' k' ≫ (sectionBaseChange L' ε).1)
        ((Category.assoc _ _ _).trans ((congrArg (specMap L' k' ≫ ·) (sectionBaseChange L' ε).2).trans (Category.comp_id _)))).I.IsInvertible := by
    rw [hback (RelEffCartierDiv.ofPoint (baseChange R cX L') _ _).I, hcε]
    exact hIε.comap_of_isOpenImmersion _
  obtain ⟨epf⟩ := nonempty_pullback_invModule_tensor_module_iso μ
    hIxL hIεL (by rw [hcx]; exact hIP) (by rw [hcε]; exact hIε)
  rw [hcx, hcε] at epf
  exact ⟨e4 ≪≫ (Scheme.Modules.pullback _).mapIso eaj ≪≫ epf⟩


end CuspDisk.Generic.Fibre
