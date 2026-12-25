import MazurOdd.BadOpen
/-! Strengthen the existing assembly by retaining its defining formula for
the infinity section. Adapted from ModularCurve.LEG1aCert.nonempty in
TianyiPeng/fermats-last-theorem, P2M/Sol/S_ModularCurve_exists_dRModelPackage_ffPin.lean,
9e5f05a1, Copyright 2026 Anthropic PBC, Apache-2.0. -/
noncomputable section
namespace AlgebraicGeometry.Scheme.Hom
open CategoryTheory CategoryTheory.Limits TopologicalSpace
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFinitePresentation f]

private theorem smoothLocus_congr {g : X ⟶ Y} [LocallyOfFinitePresentation g] (h : g = f) :
    g.smoothLocus = f.smoothLocus := by
  subst h; rfl

private theorem _root_.AlgebraicGeometry.Scheme.Hom.le_smoothLocus_of_smooth (U : X.Opens) [Smooth (U.ι ≫ f)] : U ≤ f.smoothLocus := by
  intro x hx
  have h : (Opens.map U.ι.base).obj f.smoothLocus = ⊤ := by
    rw [preimage_smoothLocus_eq U.ι f, smoothLocus_eq_top]
  have hx' : (⟨x, hx⟩ : U) ∈ (Opens.map U.ι.base).obj f.smoothLocus := by
    rw [h]; exact Opens.mem_top _
  (first | exact hx' | simpa using hx' | (have h__ := hx'; simp at h__; exact h__))


private theorem _root_.AlgebraicGeometry.Scheme.Hom.le_smoothLocus_of_smoothOfRelativeDimension (n : ℕ) (U : X.Opens)
    [SmoothOfRelativeDimension n (U.ι ≫ f)] : U ≤ f.smoothLocus :=
  haveI : Smooth (U.ι ≫ f) := SmoothOfRelativeDimension.smooth n _
  f.le_smoothLocus_of_smooth U


local instance smooth_smoothLocus_ι_comp : Smooth (f.smoothLocus.ι ≫ f) := by
  rw [← smoothLocus_eq_top_iff, ← preimage_smoothLocus_eq f.smoothLocus.ι f]
  exact f.smoothLocus.ι_preimage_self

private theorem _root_.AlgebraicGeometry.Scheme.Hom.smoothLocus_le_preimage_of_iso_over (w : X ≅ X) (hw : w.hom ≫ f = f) :
    f.smoothLocus ≤ (Opens.map w.hom.base).obj f.smoothLocus := by
  rw [preimage_smoothLocus_eq w.hom f, smoothLocus_congr f hw]


private theorem _root_.AlgebraicGeometry.Scheme.Hom.apply_mem_smoothLocus_of_iso_over (w : X ≅ X) (hw : w.hom ≫ f = f) {x : X}
    (hx : x ∈ f.smoothLocus) : w.hom.base x ∈ f.smoothLocus :=
  f.smoothLocus_le_preimage_of_iso_over w hw hx


private theorem _root_.AlgebraicGeometry.Scheme.Hom.range_comp_subset_smoothLocus_of_iso_over (w : X ≅ X) (hw : w.hom ≫ f = f)
    {T : Scheme.{u}} (s : T ⟶ X) (hs : Set.range s.base ⊆ (f.smoothLocus : Set X)) :
    Set.range (s ≫ w.hom).base ⊆ (f.smoothLocus : Set X) := by
  rintro _ ⟨t, rfl⟩
  rw [Scheme.Hom.comp_base, TopCat.comp_app]
  exact f.apply_mem_smoothLocus_of_iso_over w hw (hs ⟨t, rfl⟩)


private theorem _root_.AlgebraicGeometry.Scheme.Hom.smoothOfRelativeDimension_smoothLocus_ι_comp (n : ℕ) [IrreducibleSpace X]
    (W : X.Opens) (hW : (W : Set X).Nonempty) [hWsm : SmoothOfRelativeDimension n (W.ι ≫ f)] :
    SmoothOfRelativeDimension n (f.smoothLocus.ι ≫ f) := by
  have hWle : W ≤ f.smoothLocus := f.le_smoothLocus_of_smoothOfRelativeDimension n W

  obtain ⟨x₀, hx₀⟩ := hW
  have hirr := @Topology.IsOpenEmbedding.irreducibleSpace _ _ _ _ _ f.smoothLocus.isOpenEmbedding'
    inferInstance ⟨⟨x₀, hWle hx₀⟩⟩
  haveI : IrreducibleSpace (↥(f.smoothLocus : Scheme.{u})) := hirr

  let V : (f.smoothLocus : Scheme.{u}).Opens := (Opens.map f.smoothLocus.ι.base).obj W
  have hV : (V : Set f.smoothLocus).Nonempty := ⟨⟨x₀, hWle hx₀⟩, hx₀⟩

  have hrange : Set.range (V.ι ≫ f.smoothLocus.ι).base ⊆ Set.range W.ι.base := by
    rintro _ ⟨v, rfl⟩
    refine ⟨⟨(f.smoothLocus.ι.base (V.ι.base v)), ?_⟩, ?_⟩
    · exact v.2
    · simp
  let l : (V : Scheme.{u}) ⟶ W := IsOpenImmersion.lift W.ι (V.ι ≫ f.smoothLocus.ι) hrange
  have hl : l ≫ W.ι = V.ι ≫ f.smoothLocus.ι := IsOpenImmersion.lift_fac _ _ _
  haveI : IsOpenImmersion (l ≫ W.ι) := by rw [hl]; infer_instance
  haveI : IsOpenImmersion l := IsOpenImmersion.of_comp l W.ι
  haveI : SmoothOfRelativeDimension n (V.ι ≫ (f.smoothLocus.ι ≫ f)) := by
    have h := HasRingHomProperty.comp_of_isOpenImmersion (@SmoothOfRelativeDimension n) (f := l)
      (W.ι ≫ f) hWsm
    rwa [← Category.assoc, hl, Category.assoc] at h
  exact AlgebraicGeometry.smoothOfRelativeDimension_of_irreducibleSpace n (f.smoothLocus.ι ≫ f) V hV


end AlgebraicGeometry.Scheme.Hom

namespace P2MW.S_ModularCurve_exists_dRModelPackage_ffPin
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve ModularCurve IsLocalRing
open _root_.AlgebraicGeometry _root_.AlgebraicCurve _root_.ModularCurve
open scoped TensorProduct _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
attribute [local instance] ModularCurve.DRModelPackage.neZero_of_fact_prime

def CuspMark {p : ℕ} [Fact p.Prime] (X : DRModelPackage p) : Prop :=
  ∃ φ : ↥(TwoChartIntegralModel.chartAlgInf ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p)) →ₐ[ℤ] ℤ,
  X.εinf.1 = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
    TwoChartIntegralModel.ιInf ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p) ∧
  ∀ r, ((φ r : ℤ) : ℚ) = ((r : ↥(modularFunctionFieldFull p)) : LaurentSeries ℚ).coeff 0

set_option maxHeartbeats 6400000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem marked_cert (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) : ∃ c : LEG1aCert p, CuspMark c.pkg := by
  classical

  obtain ⟨jp, W₀, W₁, hjp, hp₀, hp₁, hneW, hgen, hcomplete, ht, hres₀, hres₁⟩ :=
    ModularCurve.DRModel.exists_chartAlgFin_valuationSubring_pair_levelP p

  have htjℚ : Transcendental ℚ (IgusaScheme.jFull p : ↥(modularFunctionFieldFull p)) := by
    intro halg
    obtain ⟨q, hq, hev⟩ := halg
    refine ModularCurve.transcendental_jq ⟨q, hq, ?_⟩
    have h0 : (algebraMap ↥(modularFunctionFieldFull p) (LaurentSeries ℚ))
        ((Polynomial.aeval (IgusaScheme.jFull p : ↥(modularFunctionFieldFull p))) q) = 0 := by
      rw [hev, map_zero]
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂,
        show (algebraMap ↥(modularFunctionFieldFull p) (LaurentSeries ℚ)) (IgusaScheme.jFull p) = jq from
          IgusaScheme.coe_jFull p] at h0
    rw [Polynomial.aeval_def]
    convert h0 using 2 <;> first | rfl | exact Subsingleton.elim _ _
  have htj : Transcendental ℤ (IgusaScheme.jFull p : ↥(modularFunctionFieldFull p)) := fun h =>
    htjℚ ((IsFractionRing.isAlgebraic_iff ℤ ℚ ↥(modularFunctionFieldFull p)).mp h)
  have hFD := ModularCurve.finiteDimensional_adjoin_jFull_modularFunctionFieldFull p
  haveI := hFD
  have hsep : Algebra.IsSeparable
      ↥(IntermediateField.adjoin ℚ ({IgusaScheme.jFull p} : Set ↥(modularFunctionFieldFull p)))
      ↥(modularFunctionFieldFull p) := inferInstance
  have hG5 := AlgebraicCurve.TwoChartIntegralModel.finite_polynomial_chartAlgFin_and_chartAlgInf ℤ ℚ
    ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p) htj hFD hsep

  haveI hflat : AlgebraicGeometry.Flat (AlgebraicCurve.TwoChartIntegralModel.toBase ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p)) :=
    AlgebraicCurve.TwoChartIntegralModel.flat_toBase ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p) (algebraMap ℤ ↥(modularFunctionFieldFull p)).injective_int
  have hFT := ModularCurve.IgusaScheme.finiteType_int_chartAlgFin_and_chartAlgInf p
  haveI := hFT.1
  haveI := hFT.2
  haveI hlofp : AlgebraicGeometry.LocallyOfFinitePresentation (AlgebraicCurve.TwoChartIntegralModel.toBase ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p)) :=
    AlgebraicCurve.TwoChartIntegralModel.locallyOfFinitePresentation_toBase ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p)

  obtain ⟨φinf, hφinf⟩ := ModularCurve.IgusaScheme.exists_algHom_int_chartAlgInf_eq_coeff_zero p

  let εinf : NeronModelInfra.SchemeHomOver (𝟙 (Spec (CommRingCat.of ℤ))) (AlgebraicCurve.TwoChartIntegralModel.toBase ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p)) :=
    ⟨Spec.map (CommRingCat.ofHom φinf.toRingHom) ≫ AlgebraicCurve.TwoChartIntegralModel.ιInf ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p), by
      rw [Category.assoc, AlgebraicCurve.TwoChartIntegralModel.ιInf_toBase, ← Spec.map_comp, ← Spec.map_id]
      congr 1
      ext1
      exact Subsingleton.elim _ _⟩
  have hεinf : Nonempty (NeronModelInfra.SchemeHomOver (𝟙 (Spec (CommRingCat.of ℤ))) (AlgebraicCurve.TwoChartIntegralModel.toBase ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p))) := ⟨εinf⟩

  have hC4ring : ∀ a : ↥(AlgebraicCurve.TwoChartIntegralModel.chartAlgInf ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p)),
      (a : ↥(modularFunctionFieldFull p)) ∈ W₀.nonunits → (p : ℤ) ∣ φinf a := by
    exact (ModularCurve.DRModel.dvd_coeffZero_of_mem_nonunits_and_exists_not_dvd_of_prime p jp hjp W₀ W₁ hp₀ hp₁ hneW hgen hcomplete ht
      φinf hφinf).1

  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hℓp : ¬ 2 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two Fact.out).mp h
    omega
  have dataAll : ∀ (d : ℕ) [NeZero d], d ∣ p → ModularPolynomialData d :=
    fun d _ _ => Classical.choice (ModularCurve.nonempty_modularPolynomialData d)
  have htrans : Transcendental (AlgebraicClosure ℚ) (ModularCurve.CharPModel.jBar p) := by
    simpa [ModularCurve.CharPModel.jBar] using ModularCurve.transcendental_coeffEmb_jq (AlgebraicClosure ℚ) p
  haveI : Fact (ModularCurve.CharPModel.jBar p ≠ 0) :=
    ⟨fun h => htrans (by rw [h]; exact isAlgebraic_zero)⟩
  haveI : FiniteDimensional
      ↥(IntermediateField.adjoin (AlgebraicClosure ℚ) ({ModularCurve.CharPModel.jBar p} : Set (modularFunctionFieldBar p)))
      (modularFunctionFieldBar p) :=
    ModularCurve.CharPModel.finiteDimensional_adjoin_jBar p dataAll
  haveI : FiniteDimensional
      ↥(IntermediateField.adjoin (AlgebraicClosure ℚ) ({(ModularCurve.CharPModel.jBar p)⁻¹} : Set (modularFunctionFieldBar p)))
      (modularFunctionFieldBar p) := by
    have h : IntermediateField.adjoin (AlgebraicClosure ℚ) ({(ModularCurve.CharPModel.jBar p)⁻¹} : Set (modularFunctionFieldBar p)) =
        IntermediateField.adjoin (AlgebraicClosure ℚ) ({ModularCurve.CharPModel.jBar p} : Set (modularFunctionFieldBar p)) := by
      apply le_antisymm
      · rw [IntermediateField.adjoin_simple_le_iff]
        exact inv_mem (IntermediateField.mem_adjoin_simple_self _ _)
      · rw [IntermediateField.adjoin_simple_le_iff]
        simpa using inv_mem (IntermediateField.mem_adjoin_simple_self (AlgebraicClosure ℚ) ((ModularCurve.CharPModel.jBar p)⁻¹))
    rw [h]; infer_instance
  obtain ⟨⟨eFin, hFin⟩, ⟨eInf, hInf⟩⟩ := ModularCurve.IgusaScheme.exists_algEquiv_tensor_chartAlg_chartRing p 2
  have htinv₀ : Transcendental ℚ ((IgusaScheme.jFull p))⁻¹ := fun halg => htjℚ (by have h := halg.inv; rwa [inv_inv] at h)
  haveI hfd_inv₀ : FiniteDimensional
      ↥(IntermediateField.adjoin ℚ ({(IgusaScheme.jFull p)⁻¹} : Set ↥(modularFunctionFieldFull p))) ↥(modularFunctionFieldFull p) :=
    AlgebraicCurve.finiteDimensional_adjoin_of_transcendental (IgusaScheme.jFull p) htinv₀
  obtain ⟨eFin₀, hFin₀'⟩ := ModularCurve.IgusaScheme.exists_algEquiv_rat_tensor_chartAlg_chartRing p 2
    ({IgusaScheme.jFull p} : Set ↥(modularFunctionFieldFull p))
  obtain ⟨eInf₀, hInf₀'⟩ := ModularCurve.IgusaScheme.exists_algEquiv_rat_tensor_chartAlg_chartRing p 2
    ({(IgusaScheme.jFull p)⁻¹} : Set ↥(modularFunctionFieldFull p))
  have hFin₀ : ∀ b : ModularCurve.IgusaScheme.chartAlgFin p 2,
      ((eFin₀ (1 ⊗ₜ b) : ↥(AlgebraicCurve.CurveModel.chartRing ℚ ({IgusaScheme.jFull p} : Set ↥(modularFunctionFieldFull p)))) : ↥(modularFunctionFieldFull p))
        = (b : ↥(modularFunctionFieldFull p)) := fun b => by rw [hFin₀' 1 b, one_smul]
  have hInf₀ : ∀ b : ModularCurve.IgusaScheme.chartAlgInf p 2,
      ((eInf₀ (1 ⊗ₜ b) : ↥(AlgebraicCurve.CurveModel.chartRing ℚ ({(IgusaScheme.jFull p)⁻¹} : Set ↥(modularFunctionFieldFull p)))) : ↥(modularFunctionFieldFull p))
        = (b : ↥(modularFunctionFieldFull p)) := fun b => by rw [hInf₀' 1 b, one_smul]
  obtain ⟨eηI, hisoI, heηI, hpinFinη, hpinInfη, hgalI, e₀I, hiso₀I, he₀I, hpinFin₀, hpinInf₀, hcompatI⟩ :=
    ModularCurve.IgusaScheme.exists_genericFibreIso_chartPin_galoisCompat_and_ratPlaceCompat
      p 2 hℓp htrans eFin hFin eInf hInf htjℚ eFin₀ hFin₀ eInf₀ hInf₀
  haveI := hisoI
  haveI := hiso₀I

  obtain ⟨v, hv, hI, hvFin, hvInf⟩ :=
    ModularCurve.IgusaScheme.exists_isPullback_twoChartIntegralModel_int_and_iso_pullback_and_iotaFin_comp_eq p 2
  obtain ⟨Iη, hIη_snd, hIη_fst⟩ := hI (AlgebraicClosure ℚ)
  obtain ⟨I₀, hI₀_snd, hI₀_fst⟩ := hI ℚ

  let θr : ↥(AlgebraicCurve.TwoChartIntegralModel.chartAlgFin ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p)) →+*
      ↥(AlgebraicCurve.CurveModel.chartRing (AlgebraicClosure ℚ) ({ModularCurve.CharPModel.jBar p} : Set (modularFunctionFieldBar p))) :=
    (eFin.toAlgHom.toRingHom.comp
      (Algebra.TensorProduct.includeRight (R := ↥(GaloisRep.ratLocalizedAt 2)) (A := (AlgebraicClosure ℚ))
        (B := ↥(ModularCurve.IgusaScheme.chartAlgFin p 2))).toRingHom).comp
      (AlgebraicCurve.TwoChartIntegralModel.chartBaseChange ℤ ↥(modularFunctionFieldFull p) ↥(GaloisRep.ratLocalizedAt 2) ({IgusaScheme.jFull p} : Set ↥(modularFunctionFieldFull p)))
  have hθr : ∀ a, ((θr a : ↥(AlgebraicCurve.CurveModel.chartRing (AlgebraicClosure ℚ)
      ({ModularCurve.CharPModel.jBar p} : Set (modularFunctionFieldBar p)))) : modularFunctionFieldBar p) =
      ⟨coeffEmb (AlgebraicClosure ℚ) ((a : ↥(modularFunctionFieldFull p)) : LaurentSeries ℚ), coeffEmb_mem_laurentBaseChange (AlgebraicClosure ℚ) (a : ↥(modularFunctionFieldFull p)).2⟩ := by
    intro a
    exact hFin (AlgebraicCurve.TwoChartIntegralModel.chartBaseChange ℤ ↥(modularFunctionFieldFull p) ↥(GaloisRep.ratLocalizedAt 2) ({IgusaScheme.jFull p} : Set ↥(modularFunctionFieldFull p)) a)
  let θ : CommRingCat.of ↥(AlgebraicCurve.TwoChartIntegralModel.chartAlgFin ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p)) ⟶
      CommRingCat.of ↥(AlgebraicCurve.CurveModel.chartRing (AlgebraicClosure ℚ) ({ModularCurve.CharPModel.jBar p} : Set (modularFunctionFieldBar p))) :=
    CommRingCat.ofHom θr
  have hfac : AlgebraicCurve.CurveModel.ι₀ (AlgebraicClosure ℚ) (ModularCurve.CharPModel.jBar p) ≫ (eηI ≫ Iη.hom) ≫
        pullback.fst (AlgebraicCurve.TwoChartIntegralModel.toBase ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p)) _ =
      Spec.map θ ≫ AlgebraicCurve.TwoChartIntegralModel.ιFin ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p) := by
    rw [Category.assoc, hIη_fst, reassoc_of% hpinFinη, hvFin]
    exact (Spec.map_comp_assoc
      (CommRingCat.ofHom (AlgebraicCurve.TwoChartIntegralModel.chartBaseChange ℤ ↥(modularFunctionFieldFull p) ↥(GaloisRep.ratLocalizedAt 2) ({IgusaScheme.jFull p} : Set ↥(modularFunctionFieldFull p))))
      (CommRingCat.ofHom (eFin.toAlgHom.toRingHom.comp
          (Algebra.TensorProduct.includeRight (R := ↥(GaloisRep.ratLocalizedAt 2)) (A := (AlgebraicClosure ℚ))
            (B := ↥(ModularCurve.IgusaScheme.chartAlgFin p 2))).toRingHom)) _).symm

  have hUne : ∀ ξ : ↥(AlgebraicCurve.CurveModel.X₀ (AlgebraicClosure ℚ) (ModularCurve.CharPModel.jBar p)),
      (AlgebraicCurve.CurveModel.ι₀ (AlgebraicClosure ℚ) (ModularCurve.CharPModel.jBar p)).base ξ ∈
        ((eηI ≫ Iη.hom) ≫ pullback.fst (AlgebraicCurve.TwoChartIntegralModel.toBase ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p)) _) ⁻¹ᵁ
          ((AlgebraicCurve.TwoChartIntegralModel.ιFin ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p)) ''ᵁ ⊤) := by
    intro ξ
    have e := congrArg (fun g => g.base ξ) hfac
    exact ⟨(Spec.map θ).base ξ, trivial, e.symm⟩

  have hspecQ : ∀ f : AlgebraicGeometry.Spec (CommRingCat.of (AlgebraicClosure ℚ)) ⟶ AlgebraicGeometry.Spec (CommRingCat.of ℚ),
      f = AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap ℚ (AlgebraicClosure ℚ))) := fun f => by
    rw [← AlgebraicGeometry.Spec.map_preimage f]
    congr 1
    ext1
    exact Subsingleton.elim _ _
  have hgfix : ∀ g : (AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ),
      (g : (AlgebraicClosure ℚ) →+* (AlgebraicClosure ℚ)).comp (algebraMap ↥(GaloisRep.ratLocalizedAt 2) (AlgebraicClosure ℚ)) = algebraMap ↥(GaloisRep.ratLocalizedAt 2) (AlgebraicClosure ℚ) := fun g => by
    ext r
    rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply ↥(GaloisRep.ratLocalizedAt 2) ℚ (AlgebraicClosure ℚ) r]
    exact g.commutes _

  have hbaseI : ∀ (x : {q : AlgebraicGeometry.Spec (CommRingCat.of (AlgebraicClosure ℚ)) ⟶
        (CurveModel.ofGenerator (AlgebraicClosure ℚ) (ModularCurve.CharPModel.jBar p) htrans).C //
        q ≫ (CurveModel.ofGenerator (AlgebraicClosure ℚ) (ModularCurve.CharPModel.jBar p) htrans).toBase = 𝟙 _}),
      (x.1 ≫ eηI ≫ CategoryTheory.Limits.pullback.fst _ _) ≫ IgusaScheme.igusaTo p 2
        = AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap ↥(GaloisRep.ratLocalizedAt 2) (AlgebraicClosure ℚ))) := fun x => by
    rw [Category.assoc, Category.assoc, CategoryTheory.Limits.pullback.condition, ← Category.assoc eηI, heηI,
      reassoc_of% x.2]

  haveI : IrreducibleSpace ↥(DRModel p) := by
    haveI := AlgebraicCurve.TwoChartIntegralModel.isIntegral ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p)
    infer_instance
  obtain ⟨W, hyW, hWsm⟩ :=
    AlgebraicGeometry.exists_mem_and_smoothOfRelativeDimension_one_of_smoothOfRelativeDimension_pullback_snd
      (AlgebraicCurve.TwoChartIntegralModel.toBase ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p)) (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ)))
      (ModularCurve.IgusaScheme.smoothOfRelativeDimension_one_pullback_snd_toBase_int_of_charZero p ℚ)
      ((DRModel.sectionFibre εinf (algebraMap ℤ ℚ) ≫ pullback.fst _ _).base (IsLocalRing.closedPoint ℚ))
      ⟨(DRModel.sectionFibre εinf (algebraMap ℤ ℚ)).base (IsLocalRing.closedPoint ℚ), rfl⟩
  haveI := hWsm

  let G3M : ∀ (κ : Type) [Field κ] [CharP κ p] [IsAlgClosed κ] (hdec : DecidableEq κ), CurveModel κ (RatFunc κ) :=
    fun κ _ _ _ hdec => (@ModularCurve.DRModel.exists_curveModel_ratFunc_closedImmersion_pair_pFibre_and_range_sectionFibre_subset_of_residue_generators p _ _ hp jp hjp W₀ W₁ hp₀ hp₁ hneW hgen hcomplete ht hres₀ hres₁ κ _ _ _ hdec).choose
  let G3cInf : ∀ (κ : Type) [Field κ] [CharP κ p] [IsAlgClosed κ] (hdec : DecidableEq κ),
      (G3M κ hdec).C ⟶ pullback (DRModel.toBase p) (Spec.map (CommRingCat.ofHom (algebraMap ℤ κ))) :=
    fun κ _ _ _ hdec => (@ModularCurve.DRModel.exists_curveModel_ratFunc_closedImmersion_pair_pFibre_and_range_sectionFibre_subset_of_residue_generators p _ _ hp jp hjp W₀ W₁ hp₀ hp₁ hneW hgen hcomplete ht hres₀ hres₁ κ _ _ _ hdec).choose_spec.choose
  let G3cZero : ∀ (κ : Type) [Field κ] [CharP κ p] [IsAlgClosed κ] (hdec : DecidableEq κ),
      (G3M κ hdec).C ⟶ pullback (DRModel.toBase p) (Spec.map (CommRingCat.ofHom (algebraMap ℤ κ))) :=
    fun κ _ _ _ hdec => (@ModularCurve.DRModel.exists_curveModel_ratFunc_closedImmersion_pair_pFibre_and_range_sectionFibre_subset_of_residue_generators p _ _ hp jp hjp W₀ W₁ hp₀ hp₁ hneW hgen hcomplete ht hres₀ hres₁ κ _ _ _ hdec).choose_spec.choose_spec.choose
  have G3spec : ∀ (κ : Type) [Field κ] [CharP κ p] [IsAlgClosed κ] (hdec : DecidableEq κ),
      (G3cInf κ hdec) ≫ pullback.snd _ _ = (G3M κ hdec).toBase ∧ (G3cZero κ hdec) ≫ pullback.snd _ _ = (G3M κ hdec).toBase ∧
      IsClosedImmersion (G3cInf κ hdec) ∧ IsClosedImmersion (G3cZero κ hdec) ∧
      (∀ x : ↥(pullback (DRModel.toBase p) (Spec.map (CommRingCat.ofHom (algebraMap ℤ κ)))),
      x ∈ Set.range (G3cInf κ hdec).base ∨ x ∈ Set.range (G3cZero κ hdec).base) ∧
      Set.range (G3cInf κ hdec).base ≠ Set.range (G3cZero κ hdec).base ∧
      IsReduced (pullback (G3cInf κ hdec) (G3cZero κ hdec)) ∧
      Nat.card ↥(pullback (G3cInf κ hdec) (G3cZero κ hdec)) = Nat.card ↥(ssJSet p κ) ∧

      (∀ (ψ : ↥(TwoChartIntegralModel.chartAlgInf ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p)) →ₐ[ℤ] ℤ)
      (ε : NeronModelInfra.SchemeHomOver (𝟙 (Spec (CommRingCat.of ℤ))) (DRModel.toBase p)),
      ε.1 = Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫
      TwoChartIntegralModel.ιInf ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p) →
      ((∀ a : ↥(TwoChartIntegralModel.chartAlgInf ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p)),
      (a : ↥(modularFunctionFieldFull p)) ∈ W₀.nonunits → (p : ℤ) ∣ ψ a) →
      Set.range (DRModel.sectionFibre ε (algebraMap ℤ κ)).base ⊆ Set.range (G3cInf κ hdec).base) ∧
      ((∀ a : ↥(TwoChartIntegralModel.chartAlgInf ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p)),
      (a : ↥(modularFunctionFieldFull p)) ∈ W₁.nonunits → (p : ℤ) ∣ ψ a) →
      Set.range (DRModel.sectionFibre ε (algebraMap ℤ κ)).base ⊆ Set.range (G3cZero κ hdec).base) ∧

      ((∃ a : ↥(TwoChartIntegralModel.chartAlgInf ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p)),
      (a : ↥(modularFunctionFieldFull p)) ∈ W₁.nonunits ∧ ¬ (p : ℤ) ∣ ψ a) →
      Disjoint (Set.range (DRModel.sectionFibre ε (algebraMap ℤ κ)).base) (Set.range (G3cZero κ hdec).base)) ∧
      ((∃ a : ↥(TwoChartIntegralModel.chartAlgInf ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p)),
      (a : ↥(modularFunctionFieldFull p)) ∈ W₀.nonunits ∧ ¬ (p : ℤ) ∣ ψ a) →
      Disjoint (Set.range (DRModel.sectionFibre ε (algebraMap ℤ κ)).base) (Set.range (G3cInf κ hdec).base))) :=
    fun κ _ _ _ hdec => (@ModularCurve.DRModel.exists_curveModel_ratFunc_closedImmersion_pair_pFibre_and_range_sectionFibre_subset_of_residue_generators p _ _ hp jp hjp W₀ W₁ hp₀ hp₁ hneW hgen hcomplete ht hres₀ hres₁ κ _ _ _ hdec).choose_spec.choose_spec.choose_spec
  have hsec : ∀ (κ : Type) [Field κ] [CharP κ p] [IsAlgClosed κ],
      Set.range (DRModel.sectionFibre εinf (algebraMap ℤ κ)).base ⊆ Set.range (G3cInf κ (Classical.decEq κ)).base :=
    fun κ _ _ _ => ((G3spec κ (Classical.decEq κ)).2.2.2.2.2.2.2.2 φinf εinf rfl).1 hC4ring

  have hN12c_gen : ∀ {k : Type} [Field k]
      (hsm : SmoothOfRelativeDimension 1 (pullback.snd (AlgebraicCurve.TwoChartIntegralModel.toBase ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p)) (Spec.map (CommRingCat.ofHom (algebraMap ℤ k))))),
      εinf.1.base ((Spec.map (CommRingCat.ofHom (algebraMap ℤ k))).base (IsLocalRing.closedPoint k))
        ∈ ((DRModel.toBase p).smoothLocus : Set ↥(DRModel p)) := by
    intro k _ hsm
    obtain ⟨W, hyW, hWsm⟩ :=
      AlgebraicGeometry.exists_mem_and_smoothOfRelativeDimension_one_of_smoothOfRelativeDimension_pullback_snd
        (AlgebraicCurve.TwoChartIntegralModel.toBase ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p)) (Spec.map (CommRingCat.ofHom (algebraMap ℤ k))) hsm
        (εinf.1.base ((Spec.map (CommRingCat.ofHom (algebraMap ℤ k))).base (IsLocalRing.closedPoint k)))
        ⟨(DRModel.sectionFibre εinf (algebraMap ℤ k)).base (IsLocalRing.closedPoint k), by
          have h1 : DRModel.sectionFibre εinf (algebraMap ℤ k) ≫ pullback.fst _ _ =
              Spec.map (CommRingCat.ofHom (algebraMap ℤ k)) ≫ εinf.1 := pullback.lift_fst _ _ _
          change (DRModel.sectionFibre εinf (algebraMap ℤ k) ≫ pullback.fst _ _).base (IsLocalRing.closedPoint k) = _
          rw [h1]
          rfl⟩
    haveI := hWsm
    exact (DRModel.toBase p).le_smoothLocus_of_smoothOfRelativeDimension 1 W hyW
  have hN12c : Set.range εinf.1.base ⊆ ((DRModel.toBase p).smoothLocus : Set ↥(DRModel p)) := by
    rintro _ ⟨𝔭, rfl⟩
    by_cases h𝔭p : 𝔭.asIdeal = Ideal.span {(p : ℤ)}
    ·

      let κ : Type := AlgebraicClosure (ZMod p)
      haveI : CharP κ p := charP_of_injective_algebraMap (algebraMap (ZMod p) κ).injective p
      have hκred : IsReduced (pullback (AlgebraicCurve.TwoChartIntegralModel.toBase ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p)) (Spec.map (CommRingCat.ofHom (algebraMap ℤ κ)))) :=
        ModularCurve.DRModel.isReduced_pullback_toBase_of_charP p κ
      have hC4ring' := (ModularCurve.DRModel.dvd_coeffZero_of_mem_nonunits_and_exists_not_dvd_of_prime p jp hjp W₀ W₁ hp₀ hp₁ hneW
        hgen hcomplete ht φinf hφinf).2
      have hdisj := ((G3spec κ (Classical.decEq κ)).2.2.2.2.2.2.2.2 φinf εinf rfl).2.2.1 hC4ring'
      have hy : (DRModel.sectionFibre εinf (algebraMap ℤ κ)).base (IsLocalRing.closedPoint κ) ∉
          Set.range (G3cZero κ (Classical.decEq κ)).base :=
        Set.disjoint_left.mp hdisj ⟨IsLocalRing.closedPoint κ, rfl⟩
      have hmem := @AlgebraicGeometry.mem_smoothLocus_of_not_mem_range_of_isClosedImmersion ℤ _ (DRModel p)
        (AlgebraicCurve.TwoChartIntegralModel.toBase ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p)) hflat hlofp κ _ (Spec.map (CommRingCat.ofHom (algebraMap ℤ κ))) hκred
        (G3M κ (Classical.decEq κ)).C (G3M κ (Classical.decEq κ)).C (G3M κ (Classical.decEq κ)).toBase inferInstance
        (G3cInf κ (Classical.decEq κ)) (G3cZero κ (Classical.decEq κ))
        (G3spec κ (Classical.decEq κ)).2.2.1 (G3spec κ (Classical.decEq κ)).2.2.2.1
        (G3spec κ (Classical.decEq κ)).1 (G3spec κ (Classical.decEq κ)).2.2.2.2.1 _ hy
      have h1 : DRModel.sectionFibre εinf (algebraMap ℤ κ) ≫ pullback.fst _ _ =
          Spec.map (CommRingCat.ofHom (algebraMap ℤ κ)) ≫ εinf.1 := pullback.lift_fst _ _ _
      have h2 : (pullback.fst (AlgebraicCurve.TwoChartIntegralModel.toBase ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p)) (Spec.map (CommRingCat.ofHom (algebraMap ℤ κ)))).base
            ((DRModel.sectionFibre εinf (algebraMap ℤ κ)).base (IsLocalRing.closedPoint κ)) =
          εinf.1.base ((Spec.map (CommRingCat.ofHom (algebraMap ℤ κ))).base (IsLocalRing.closedPoint κ)) := by
        change (DRModel.sectionFibre εinf (algebraMap ℤ κ) ≫ pullback.fst _ _).base (IsLocalRing.closedPoint κ) = _
        rw [h1]
        rfl
      have hpt : (Spec.map (CommRingCat.ofHom (algebraMap ℤ κ))).base (IsLocalRing.closedPoint κ) = 𝔭 := by
        apply PrimeSpectrum.ext
        change Ideal.comap (algebraMap ℤ κ) (IsLocalRing.closedPoint κ).asIdeal = 𝔭.asIdeal
        rw [h𝔭p, show (IsLocalRing.closedPoint κ).asIdeal = ⊥ from Ideal.eq_bot_of_prime _]
        change RingHom.ker (algebraMap ℤ κ) = Ideal.span {(p : ℤ)}
        have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
        have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
          ((Ideal.span_singleton_prime hp0).mpr (Nat.prime_iff_prime_int.mp Fact.out)).isMaximal
            (by rwa [Ne, Ideal.span_singleton_eq_bot])
        refine (hmax.eq_of_le (RingHom.ker_ne_top _) ?_).symm
        rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_natCast]
        exact CharP.cast_eq_zero κ p
      rw [← hpt, ← h2]
      exact hmem
    · by_cases h0 : 𝔭.asIdeal = ⊥
      ·
        have hpt : (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))).base (IsLocalRing.closedPoint ℚ) = 𝔭 := by
          apply PrimeSpectrum.ext
          change Ideal.comap (algebraMap ℤ ℚ) (IsLocalRing.closedPoint ℚ).asIdeal = 𝔭.asIdeal
          rw [h0, show (IsLocalRing.closedPoint ℚ).asIdeal = ⊥ from Ideal.eq_bot_of_prime _]
          exact (RingHom.injective_iff_ker_eq_bot _).mp (algebraMap ℤ ℚ).injective_int
        rw [← hpt]
        exact hN12c_gen (ModularCurve.IgusaScheme.smoothOfRelativeDimension_one_pullback_snd_toBase_int_of_charZero p ℚ)
      ·
        set g := Submodule.IsPrincipal.generator 𝔭.asIdeal with hg
        have hspan : Ideal.span {g} = 𝔭.asIdeal := Ideal.span_singleton_generator _
        have hg0 : g ≠ 0 := fun h => h0 (by rw [← hspan, h, Ideal.span_singleton_eq_bot])
        have hgprime : Prime g := (Ideal.span_singleton_prime hg0).mp (hspan ▸ 𝔭.isPrime)
        set ℓ := g.natAbs with hℓ
        have hℓprime : ℓ.Prime := Int.prime_iff_natAbs_prime.mp hgprime
        haveI : Fact ℓ.Prime := ⟨hℓprime⟩
        have hspanℓ : 𝔭.asIdeal = Ideal.span {(ℓ : ℤ)} := by rw [← hspan, hℓ, Int.span_natAbs]
        have hℓp' : ¬ ℓ ∣ p := by
          intro hdvd
          have : ℓ = p := (Nat.prime_dvd_prime_iff_eq hℓprime Fact.out).mp hdvd
          exact h𝔭p (by rw [hspanℓ, this])
        have hpt : (Spec.map (CommRingCat.ofHom (algebraMap ℤ (ZMod ℓ)))).base (IsLocalRing.closedPoint (ZMod ℓ)) = 𝔭 := by
          apply PrimeSpectrum.ext
          change Ideal.comap (algebraMap ℤ (ZMod ℓ)) (IsLocalRing.closedPoint (ZMod ℓ)).asIdeal = 𝔭.asIdeal
          rw [hspanℓ, show (IsLocalRing.closedPoint (ZMod ℓ)).asIdeal = ⊥ from Ideal.eq_bot_of_prime _]
          exact ZMod.ker_intCastRingHom ℓ
        rw [← hpt]
        exact hN12c_gen (ModularCurve.IgusaScheme.smoothOfRelativeDimension_one_pullback_snd_toBase_int_of_charP p ℓ hℓp' (ZMod ℓ))

  obtain ⟨w, hw_over, hw_invol, ψ₀, hwε, hψ₀W₁, hψ₀W₀⟩ :=
    ModularCurve.DRModel.exists_iso_comp_toBase_eq_and_hom_comp_hom_eq_id_and_exists_algHom_comp_hom_eq
      p hp jp hjp W₀ W₁ hp₀ hp₁ hneW hgen hcomplete ht hres₀ hres₁ φinf hφinf

  let εzero : NeronModelInfra.SchemeHomOver (𝟙 (Spec (CommRingCat.of ℤ))) (AlgebraicCurve.TwoChartIntegralModel.toBase ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p)) :=
    ⟨εinf.1 ≫ w.hom, by rw [Category.assoc]; exact (congrArg (εinf.1 ≫ ·) hw_over).trans εinf.2⟩
  have hεzero : εzero.1 = Spec.map (CommRingCat.ofHom ψ₀.toRingHom) ≫
      AlgebraicCurve.TwoChartIntegralModel.ιInf ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p) := hwε
  have hsec0 : ∀ (κ : Type) [Field κ] [CharP κ p] [IsAlgClosed κ],
      Set.range (DRModel.sectionFibre εzero (algebraMap ℤ κ)).base ⊆ Set.range (G3cZero κ (Classical.decEq κ)).base :=
    fun κ _ _ _ => ((G3spec κ (Classical.decEq κ)).2.2.2.2.2.2.2.2 ψ₀ εzero hεzero).2.1 hψ₀W₁

  have hN12c0 : Set.range εzero.1.base ⊆ ((DRModel.toBase p).smoothLocus : Set ↥(DRModel p)) :=
    (DRModel.toBase p).range_comp_subset_smoothLocus_of_iso_over w hw_over εinf.1 hN12c
  refine ⟨⟨
    {
      isProper := ModularCurve.IgusaScheme.isProper_toBase_int p
      flat := hflat
      isIntegral := AlgebraicCurve.TwoChartIntegralModel.isIntegral ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p)
      normal := fun U hU =>
        AlgebraicCurve.TwoChartIntegralModel.isIntegrallyClosed_sections_of_isAffineOpen ℤ ↥(modularFunctionFieldFull p)
          (IgusaScheme.jFull p) U hU
      M₀ := CurveModel.ofGenerator ℚ (IgusaScheme.jFull p) htjℚ
      e₀ := e₀I ≫ I₀.hom
      e₀_iso := inferInstance
      he₀ := by
        change (e₀I ≫ I₀.hom) ≫ pullback.snd (AlgebraicCurve.TwoChartIntegralModel.toBase ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p)) _ = _
        rw [Category.assoc, hI₀_snd]; exact he₀I
      Mη := CurveModel.ofGenerator (AlgebraicClosure ℚ) (ModularCurve.CharPModel.jBar p) htrans
      eη := eηI ≫ Iη.hom
      eη_iso := inferInstance
      heη := by
        change (eηI ≫ Iη.hom) ≫ pullback.snd (AlgebraicCurve.TwoChartIntegralModel.toBase ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p)) _ = _
        rw [Category.assoc, hIη_snd]; exact heηI
      hgal := by

        intro g x x' hx
        apply hgalI g x x'
        apply hv.hom_ext
        · simp only [Category.assoc] at hx ⊢
          rw [← hIη_fst]
          exact hx
        · rw [hbaseI x', Category.assoc, hbaseI x, ← AlgebraicGeometry.Spec.map_comp]
          change _ = AlgebraicGeometry.Spec.map (CommRingCat.ofHom ((g : (AlgebraicClosure ℚ) →+* (AlgebraicClosure ℚ)).comp (algebraMap ↥(GaloisRep.ratLocalizedAt 2) (AlgebraicClosure ℚ))))
          rw [hgfix g]
      hcompat := by

        intro x y x₀ hy hx₀
        refine hcompatI x (y ≫ I₀.inv) x₀ ?_ ?_
        · apply hv.hom_ext
          · rw [Category.assoc, Category.assoc, ← hI₀_fst, ← Category.assoc I₀.inv, I₀.inv_hom_id, Category.id_comp,
              Category.assoc, Category.assoc, ← hIη_fst]
            simp only [Category.assoc] at hy
            exact hy
          · rw [hbaseI x, Category.assoc, Category.assoc, CategoryTheory.Limits.pullback.condition,
              ← Category.assoc I₀.inv, ← Category.assoc y]
            have h1 : I₀.inv ≫ CategoryTheory.Limits.pullback.snd _ _ = CategoryTheory.Limits.pullback.snd _ _ := by
              rw [← hI₀_snd, ← Category.assoc, I₀.inv_hom_id, Category.id_comp]
            rw [Category.assoc y, h1, ← Category.assoc y,
              hspecQ (y ≫ CategoryTheory.Limits.pullback.snd (AlgebraicCurve.TwoChartIntegralModel.toBase ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p))
                (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ)))),
              ← AlgebraicGeometry.Spec.map_comp]
            change AlgebraicGeometry.Spec.map (CommRingCat.ofHom ((algebraMap ℚ (AlgebraicClosure ℚ)).comp (algebraMap ↥(GaloisRep.ratLocalizedAt 2) ℚ))) = _
            rw [← IsScalarTower.algebraMap_eq ↥(GaloisRep.ratLocalizedAt 2) ℚ (AlgebraicClosure ℚ)]
        · have h2 : y ≫ CategoryTheory.inv (e₀I ≫ I₀.hom) = (y ≫ I₀.inv) ≫ CategoryTheory.inv e₀I := by
            rw [CategoryTheory.IsIso.inv_comp, CategoryTheory.IsIso.Iso.inv_hom, Category.assoc]
          rw [← h2]
          exact hx₀
      εinf := εinf
      εzero := εzero
      smoothLocus := (DRModel.toBase p).smoothLocus
      smoothLocus_relDim := (DRModel.toBase p).smoothOfRelativeDimension_smoothLocus_ι_comp 1 W ⟨_, hyW⟩
      smoothLocus_maximal := fun U hU => by haveI := hU; exact (DRModel.toBase p).le_smoothLocus_of_smooth U
      εinf_mem_smoothLocus := hN12c
      εzero_mem_smoothLocus := hN12c0
      smooth_away := ModularCurve.IgusaScheme.smooth_pullback_snd_toBase_int_localizationAway p
      pFibre_reduced := ModularCurve.DRModel.isReduced_pFibre p hp
      ratModel := fun κ _ _ _ => G3M κ (Classical.decEq κ)
      compInf := fun κ _ _ _ => G3cInf κ (Classical.decEq κ)
      compZero := fun κ _ _ _ => G3cZero κ (Classical.decEq κ)
      compInf_over := fun κ _ _ _ => (G3spec κ (Classical.decEq κ)).1
      compZero_over := fun κ _ _ _ => (G3spec κ (Classical.decEq κ)).2.1
      compInf_isClosedImmersion := fun κ _ _ _ => (G3spec κ (Classical.decEq κ)).2.2.1
      compZero_isClosedImmersion := fun κ _ _ _ => (G3spec κ (Classical.decEq κ)).2.2.2.1
      comp_jointly_surjective := fun κ _ _ _ => (G3spec κ (Classical.decEq κ)).2.2.2.2.1
      range_compInf_ne := fun κ _ _ _ => (G3spec κ (Classical.decEq κ)).2.2.2.2.2.1
      crossing_reduced := fun κ _ _ _ => (G3spec κ (Classical.decEq κ)).2.2.2.2.2.2.1
      crossing_card := fun κ _ _ _ hdec => by

        obtain rfl : hdec = Classical.decEq κ := Subsingleton.elim _ _
        exact (G3spec κ (Classical.decEq κ)).2.2.2.2.2.2.2.1
      εinf_mem_compInf := hsec
      εzero_mem_compZero := hsec0
      w := w
      w_over := hw_over
      w_invol := hw_invol
      w_sections := rfl
      chartFin_finite := hG5.1
      chartInf_finite := hG5.2
    }, ?_, ?_⟩, ⟨φinf,rfl,hφinf⟩⟩
  ·
    exact ⟨⟨(AlgebraicCurve.CurveModel.ι₀ (AlgebraicClosure ℚ) (ModularCurve.CharPModel.jBar p)).base (Classical.arbitrary _),
      hUne _⟩⟩
  ·
    intro a
    haveI : Nonempty ((((eηI ≫ Iη.hom) ≫ pullback.fst (AlgebraicCurve.TwoChartIntegralModel.toBase ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p)) _) ⁻¹ᵁ
        ((AlgebraicCurve.TwoChartIntegralModel.ιFin ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p)) ''ᵁ ⊤))) :=
      ⟨⟨_, hUne (Classical.arbitrary _)⟩⟩
    have key := AlgebraicCurve.CurveModel.ofGenerator_ffEquiv_symm_germToFunctionField (AlgebraicClosure ℚ) (ModularCurve.CharPModel.jBar p)
      htrans ((eηI ≫ Iη.hom) ≫ pullback.fst (AlgebraicCurve.TwoChartIntegralModel.toBase ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p)) _)
      (AlgebraicCurve.TwoChartIntegralModel.ιFin ℤ ↥(modularFunctionFieldFull p) (IgusaScheme.jFull p)) θ hfac a
    refine (congrArg (fun y : modularFunctionFieldBar p => (y : LaurentSeries (AlgebraicClosure ℚ))) key).trans ?_
    simp only [θ, CommRingCat.hom_ofHom, hθr]
end P2MW.S_ModularCurve_exists_dRModelPackage_ffPin
