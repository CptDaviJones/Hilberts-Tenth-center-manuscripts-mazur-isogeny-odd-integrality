import MazurOdd.PrimeShape
import MazurOdd.PoleBound

/-! Connecting the actual kernel to an oriented rational place.
The five explicit interfaces specialise statements of TianyiPeng/fermats-last-theorem,
commit 9e5f05a13048588eeef806e16f4cb2161801bc8a (Apache-2.0, Copyright 2026 Anthropic, PBC).
This module can be tested independently. The native instantiation is in ActualPole.lean. -/

namespace StablePlace
open AlgebraicCurve ModularCurve WeierstrassCurve Affine
open scoped Classical
noncomputable section

def SmoothVelu : Prop :=
  ∀ (W : WeierstrassCurve L) [W.IsElliptic] (n : ℕ) (Q : W.toAffine.Point),
    addOrderOf Q = 2 * n + 1 →
    (W.veluQuotient (W.oddOrderSummingSet Q n)).Δ ≠ 0

def RootVelu : Prop :=
  ∀ (W : WeierstrassCurve L) [W.IsElliptic] (n : ℕ) (Q : W.toAffine.Point),
    addOrderOf Q = 2 * n + 1 →
    ∀ (hΔ : (W.veluQuotient (W.oddOrderSummingSet Q n)).Δ ≠ 0)
      (data : ModularPolynomialData (2 * n + 1)),
    letI : (W.veluQuotient (W.oddOrderSummingSet Q n)).IsElliptic :=
      ⟨isUnit_iff_ne_zero.mpr hΔ⟩
    (data.Φ.map (Polynomial.eval₂RingHom (Int.castRingHom L) W.j)).IsRoot
      (W.veluQuotient (W.oddOrderSummingSet Q n)).j

def LiftRoot : Prop :=
  ∀ (p : ℕ) [NeZero p], p.Prime → ∀ (data : ModularPolynomialData p) (a b : L),
    data.Φ.eval₂ (Polynomial.aeval (R := ℤ) a).toRingHom b = 0 →
    ∃ x : Pt p, x.deg = 1 ∧
      0 < x.ord (jBar p - algebraMap L (M p) a) ∧
      0 < x.ord (jpBar p - algebraMap L (M p) b)

def UniqueLift : Prop :=
  ∀ (p : ℕ) [NeZero p], p.Prime → ∀ (data : ModularPolynomialData p) (a b : L),
    data.Φ.eval₂ (Polynomial.aeval (R := ℤ) a).toRingHom b = 0 →
    (data.Φ.map (Polynomial.aeval (R := ℤ) a).toRingHom).rootMultiplicity b = 1 →
    ∀ x y : Pt p,
    0 < x.ord (jBar p - algebraMap L (M p) a) →
    0 < x.ord (jpBar p - algebraMap L (M p) b) →
    0 < y.ord (jBar p - algebraMap L (M p) a) →
    0 < y.ord (jpBar p - algebraMap L (M p) b) → x = y

def SymmetricData : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)], ∃ data : ModularPolynomialData p, Symmetric data

theorem actual_root_of (smooth : SmoothVelu) (root : RootVelu)
    (p : ℕ) [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2) (data : ModularPolynomialData p)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (Q : (E.toAffine.baseChange L).Point)
    (ho : addOrderOf Q = p) :
    AtRoot data (algebraMap ℚ L E.j) (quotientJ E Q) := by
  obtain ⟨n, hn⟩ := hp.odd_of_ne_two hp2
  have he : p = 2 * n + 1 := by omega
  subst he
  let W := E.map (algebraMap ℚ L)
  let V := W.veluQuotient (W.oddOrderSummingSet Q n)
  have hΔ : V.Δ ≠ 0 := smooth W n Q ho
  let : V.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  have h := root W n Q ho hΔ data
  change (data.Φ.map (Polynomial.eval₂RingHom (Int.castRingHom L) W.j)).IsRoot V.j at h
  have hsource : W.j = algebraMap ℚ L E.j := E.map_j _
  have htarget : V.j = quotientJ E Q := by
    unfold quotientJ
    rw [show addOrderOf Q / 2 = n by omega]
    change V.j = V.c₄ ^ 3 / V.Δ
    rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ',
      div_eq_mul_inv, mul_comm]
  rw [Polynomial.IsRoot, Polynomial.eval_map, hsource, htarget] at h
  exact h

theorem actual_pole_of (smooth : SmoothVelu) (root : RootVelu)
    (symm : SymmetricData) (lift : LiftRoot) (unique : UniqueLift)
    (p : ℕ) [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (Q : (E.toAffine.baseChange L).Point)
    (ho : addOrderOf Q = p)
    (hs : ∀ σ : L ≃ₐ[ℚ] L, ∃ k : ℕ, Point.map (W' := E.toAffine) σ.toAlgHom Q = k • Q)
    (ℓ : ℕ) (hl : ℓ.Prime) (hd : ℓ ∣ E.j.den) :
    ∃ (A : ValuationSubring L) (a b : L) (x : Pt p), A.LiesOverPrime ℓ ∧
      ((a = algebraMap ℚ L E.j ∧ b = quotientJ E Q) ∨
       (a = quotientJ E Q ∧ b = algebraMap ℚ L E.j)) ∧
      1 < A.valuation a ∧ A.valuation b = A.valuation a ^ p ∧ x.deg = 1 ∧
      (∀ σ : L ≃ₐ[ℚ] L, arithmeticGalois (modularFunctionFieldFull p) σ • x = x) ∧
      Over x a b := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨data, hsymm⟩ := symm p
  obtain ⟨A,hA,hx⟩ := PoleBound.exists_gt_one hl hd
  have hr := actual_root_of smooth root p hp hp2 data E Q ho
  have ex : Existence data := lift p hp data
  have un : Uniqueness data := by
    intro a b ha hm x y h₁ h₂
    exact unique p hp data a b ha hm x y h₁.1 h₁.2 h₂.1 h₂.2
  obtain ⟨a,b,x,h⟩ := rational_modular_place A.valuation hp hp2 data hsymm E Q ho hs hx hr ex un
  exact ⟨A,a,b,x,hA,h⟩

end
end StablePlace
