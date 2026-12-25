import MazurOdd.StableVelu
import Definitions.Def_ModularCurve_MazurStepThreeInputs
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
Stable cyclic kernels and rational places of the FLT modular function field.
Adapted from TianyiPeng/fermats-last-theorem, commit
9e5f05a13048588eeef806e16f4cb2161801bc8a,
P2M/Sol/S_ModularCurve_moduliPointExists_jQuotVelu_of_mult_two.lean.
Copyright 2026 Anthropic, PBC. SPDX-License-Identifier: Apache-2.0.

The geometric inputs use the FLT evaluation and uniqueness statements at a
single level. No Galois equivariance of places is supplied as a hypothesis.
-/

namespace StablePlace
open AlgebraicCurve ModularCurve WeierstrassCurve Affine
open scoped Classical
noncomputable section

abbrev L := AlgebraicClosure ℚ
abbrev M (p : ℕ) := modularFunctionFieldBar p
abbrev Pt (p : ℕ) := Place L (modularFunctionFieldBar p)
variable {p : ℕ} [NeZero p]

def Over (x : Pt p) (a b : L) : Prop :=
  0 < x.ord (jBar p - algebraMap L (M p) a) ∧
  0 < x.ord (jpBar p - algebraMap L (M p) b)

def AtRoot (data : ModularPolynomialData p) (a b : L) : Prop :=
  data.Φ.eval₂ (Polynomial.aeval (R := ℤ) a).toRingHom b = 0

def Simple (data : ModularPolynomialData p) (a b : L) : Prop :=
  (data.Φ.map (Polynomial.aeval (R := ℤ) a).toRingHom).rootMultiplicity b = 1

/-- Standalone geometric input at the chosen level. -/
def Existence (data : ModularPolynomialData p) : Prop :=
  ∀ a b : L, AtRoot data a b → ∃ x : Pt p, x.deg = 1 ∧ Over x a b

/-- Only simple roots are required to lift uniquely. -/
def Uniqueness (data : ModularPolynomialData p) : Prop :=
  ∀ a b : L, AtRoot data a b → Simple data a b →
    ∀ x x' : Pt p, Over x a b → Over x' a b → x = x'

theorem simple_of_derivative_ne (data : ModularPolynomialData p) (a b : L)
    (hr : AtRoot data a b)
    (hd : (data.Φ.map (Polynomial.aeval (R := ℤ) a).toRingHom).derivative.eval b ≠ 0) :
    Simple data a b := by
  let f := data.Φ.map (Polynomial.aeval (R := ℤ) a).toRingHom
  have hn : f ≠ 0 := (data.monic.map _).ne_zero
  have hroot : f.IsRoot b := by
    rw [Polynomial.IsRoot, show f = _ from rfl, Polynomial.eval_map]
    exact hr
  apply Nat.le_antisymm _ ((Polynomial.rootMultiplicity_pos hn).mpr hroot)
  exact le_of_not_gt fun h => hd ((Polynomial.one_lt_rootMultiplicity_iff_isRoot hn).mp h).2

omit [NeZero p] in
private theorem fixed_sub (σ : L ≃ₐ[ℚ] L) (f : M p) (a : L)
    (hf : arithmeticGalois (modularFunctionFieldFull p) σ • f = f)
    (ha : σ a = a) :
    arithmeticGalois (modularFunctionFieldFull p) σ •
        (f - algebraMap L (M p) a) = f - algebraMap L (M p) a := by
  have hb : (SemilinearAut.baseAut (arithmeticGalois (modularFunctionFieldFull p) σ)) a = a :=
    ha
  rw [smul_sub, hf, SemilinearAut.smul_algebraMap, hb]

theorem over_galois (σ : L ≃ₐ[ℚ] L) (x : Pt p) (a b : L)
    (ha : σ a = a) (hb : σ b = b) (hx : Over x a b) :
    Over (arithmeticGalois (modularFunctionFieldFull p) σ • x) a b := by
  let g := arithmeticGalois (modularFunctionFieldFull p) σ
  have hj : g • jBar p = jBar p := Subtype.ext (coeffMap_coeffEmb σ _)
  have hjp : g • jpBar p = jpBar p := Subtype.ext (coeffMap_coeffEmb σ _)
  have transfer (f : M p) (hf : g • f = f) (h : 0 < x.ord f) : 0 < (g • x).ord f := by
    have e := SemilinearAut.ord_smul g x f
    rw [hf] at e
    exact e.symm ▸ h
  exact ⟨transfer _ (fixed_sub σ _ _ hj ha) hx.1,
         transfer _ (fixed_sub σ _ _ hjp hb) hx.2⟩

def quotientJ (E : WeierstrassCurve ℚ) (Q : (E.toAffine.baseChange L).Point) : L :=
  let V := (E.baseChange L).veluQuotient
      ((E.baseChange L).oddOrderSummingSet Q (addOrderOf Q / 2))
  V.c₄ ^ 3 / V.Δ

/-- For any odd prime p, the kernel generator need only generate a
Galois-stable subgroup. The pole and the geometry enter through the two
root conditions and the two geometric inputs. -/
theorem of_stable_kernel (hp : p.Prime) (hp2 : p ≠ 2) (data : ModularPolynomialData p)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (Q : (E.toAffine.baseChange L).Point)
    (ho : addOrderOf Q = p)
    (hs : ∀ σ : L ≃ₐ[ℚ] L, ∃ k : ℕ, Point.map (W' := E.toAffine) σ.toAlgHom Q = k • Q)
    (hr : AtRoot data (algebraMap ℚ L E.j) (quotientJ E Q))
    (hm : Simple data (algebraMap ℚ L E.j) (quotientJ E Q))
    (ex : Existence data) (un : Uniqueness data) :
    ∃ x : Place L (modularFunctionFieldBar p), x.deg = 1 ∧
      (∀ σ : L ≃ₐ[ℚ] L, arithmeticGalois (modularFunctionFieldFull p) σ • x = x) ∧
      0 < x.ord (jBar p - algebraMap L (M p) (algebraMap ℚ L E.j)) ∧
      0 < x.ord (jpBar p - algebraMap L (M p) (quotientJ E Q)) := by
  obtain ⟨q,hq⟩ := StableVelu.jquot_rational E Q (ho.symm ▸ hp) (ho.symm ▸ hp2) hs
  change algebraMap ℚ L q = quotientJ E Q at hq
  obtain ⟨x,hd,hx⟩ := ex _ _ hr
  refine ⟨x,hd,?_,hx⟩
  intro σ
  have hb : σ (quotientJ E Q) = quotientJ E Q := by rw [← hq, σ.commutes]
  exact un _ _ hr hm _ _ (over_galois σ x _ _ (σ.commutes _) hb hx) hx

end
end StablePlace
