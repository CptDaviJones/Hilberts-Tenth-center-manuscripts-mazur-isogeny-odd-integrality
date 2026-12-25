import MazurOdd.LeadingTerm
import MazurOdd.OrderedPlace
import Mathlib.Algebra.Polynomial.Roots

/-!
The degree calculation follows P2M/Sol/S_ModularCurve_dedekindPsi_prime.lean,
TianyiPeng/fermats-last-theorem, 9e5f05a13048588eeef806e16f4cb2161801bc8a.
Copyright 2026 Anthropic, PBC. SPDX-License-Identifier: Apache-2.0.

Monicity in the second variable and symmetry imply a degree bound in both
variables for the remainder. The unique possible term with maximal pole
order in this remainder then has coefficient zero by the q-expansion.
-/

namespace StablePlace
open Polynomial PoleDerivative ModularCurve
noncomputable section

private theorem symm_coeff_bound (K : Type*) [Field K] [CharZero K]
    (F : Polynomial (Polynomial ℤ)) (p : ℕ) (hd : F.natDegree ≤ p)
    (hs : ∀ x y : K, F.eval₂ (aeval (R := ℤ) x).toRingHom y =
      F.eval₂ (aeval (R := ℤ) y).toRingHom x) (j : ℕ) (hj : j ≤ p) :
    (F.coeff j).natDegree ≤ p := by
  let _ : Infinite K := Infinite.of_injective (fun n : ℕ => (n : K)) Nat.cast_injective
  let I := Finset.range (p+1)
  have ex (x : K) : F.map (aeval (R := ℤ) x).toRingHom =
      ∑ n ∈ I, ((F.coeff n).map (algebraMap ℤ K)) * C (x^n) := by
    apply Polynomial.funext
    intro y
    rw [eval_map, hs]
    conv_lhs => rw [F.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd)]
    simp only [I, eval₂_finsetSum, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
      eval_finsetSum, eval_mul, eval_C, eval_map, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, aeval_def]
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have hh : (∑ n ∈ I, C (algebraMap ℤ K ((F.coeff n).coeff i)) * X ^ n) =
      (0 : Polynomial K) := by
    apply Polynomial.funext
    intro x
    have e := congrArg (fun P : Polynomial K => P.coeff i) (ex x)
    simp only [coeff_map, coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi),
      map_zero, finsetSum_coeff, coeff_mul_C] at e
    simpa only [eval_finsetSum, eval_mul, eval_C, eval_X, eval_pow, eval_zero] using e.symm
  have h := congrArg (fun P : Polynomial K => P.coeff j) hh
  have hjI : j ∈ I := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero, Finset.sum_ite_eq,
    if_pos hjI] at h
  simpa using h

def remainder (p : ℕ) (F : Polynomial (Polynomial ℤ)) :=
  F - (C (X^(p+1)) + X^(p+1) - C (X^p) * X^p)

private theorem rem_symmetric (K : Type*) [Field K] {p : ℕ} [NeZero p]
    (data : ModularPolynomialData p) (h : SymmetricAt K data) :
    ∀ x y : K, (remainder p data.Φ).eval₂ (aeval (R := ℤ) x).toRingHom y =
      (remainder p data.Φ).eval₂ (aeval (R := ℤ) y).toRingHom x := by
  intro x y
  simp only [remainder, eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X]
  rw [h x y]
  simp [add_comm,mul_comm]

private theorem rem_degree {p : ℕ} [NeZero p] (data : ModularPolynomialData p)
    (hd : data.Φ.natDegree = p+1) : (remainder p data.Φ).natDegree ≤ p := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have h0 : i ≠ 0 := by omega
  by_cases e : i = p + 1
  · have hh : data.Φ.coeff i = 1 := by rw [e, ← hd]; exact data.monic
    simp only [remainder, coeff_sub, coeff_add, coeff_C, coeff_X_pow, coeff_C_mul_X_pow, hh, if_neg h0, if_pos e, if_neg hi.ne']; simp
  · have hh := coeff_eq_zero_of_natDegree_lt (p := data.Φ) (n := i) (by omega)
    simp only [remainder, coeff_sub, coeff_add, coeff_C, coeff_X_pow, coeff_C_mul_X_pow, hh, if_neg h0, if_neg e, if_neg hi.ne']; simp

theorem shape_of_symmetric {p : ℕ} [NeZero p] (hp : p.Prime)
    (data : ModularPolynomialData p) (h : Symmetric data)
    :
    ∃ (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℤ),
      data.Φ = shape p s c ∧
      ∀ t ∈ s, t.1 ≤ p ∧ t.2 ≤ p ∧ (t.1 < p ∨ t.2 < p) := by
  let R := remainder p data.Φ
  have hd : data.Φ.natDegree = p+1 := by
    rw [data.natDegree_eq, dedekindPsi, Finset.sum_filter, hp.divisors, Finset.sum_pair hp.one_lt.ne]
    simp [hp.squarefree, Nat.div_self hp.pos]
  have hR : R.natDegree ≤ p := rem_degree data hd
  let _ : CharZero (LaurentSeries ℚ) :=
    (RingHom.charZero_iff (algebraMap ℚ (LaurentSeries ℚ)).injective).mp inferInstance
  have hRi : ∀ i ≤ p, (R.coeff i).natDegree ≤ p :=
    symm_coeff_bound (LaurentSeries ℚ) R p hR
      (rem_symmetric _ data (symmetry_cast data h))
  let I := Finset.range (p+1)
  let c := fun t : ℕ × ℕ => (R.coeff t.2).coeff t.1
  let f := fun t : ℕ × ℕ => C (C (c t) * X^t.1) * X^t.2
  have H : R = ∑ t ∈ I ×ˢ I, f t := by
    rw [Finset.sum_product, Finset.sum_comm]
    conv_lhs => rw [R.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hR)]
    apply Finset.sum_congr rfl
    intro i hi
    have hdeg := hRi i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    conv_lhs => rw [(R.coeff i).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hdeg)]
    rw [map_sum, Finset.sum_mul]
  have hfull : data.Φ = shape p (I ×ˢ I) c := by
    change data.Φ = _ + ∑ t ∈ I ×ˢ I, f t
    rw [← H]
    unfold R remainder
    abel
  have hz : c (p,p) = 0 := by
    apply leading_corner hp c
    have hz := data.eval_eq_zero
    rw [hfull] at hz
    have eC (z : ℤ) : evalAtJ (Polynomial.C z) = (z : LaurentSeries ℚ) := by
      simpa only [Int.cast_id, RingHom.comp_apply] using map_intCast (evalAtJ.comp Polynomial.C) z
    simp only [shape,I,eval₂_add,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_finsetSum,eval₂_C,
      eval₂_X,map_pow,map_mul,evalAtJ_X,eC,mul_assoc] at hz
    exact hz
  have hf : f (p,p) = 0 := by simp [f,hz]
  have H' := Finset.sum_erase_add (I ×ˢ I) f (show (p,p) ∈ I ×ˢ I by simp [I])
  rw [hf,add_zero] at H'
  refine ⟨(I ×ˢ I).erase (p,p),c,?_,?_⟩
  · unfold shape
    rw [show (∑ t ∈ (I ×ˢ I).erase (p,p), C (C (c t) * X^t.1) * X^t.2) = R from
      H'.trans H.symm]
    unfold R remainder
    abel
  · rintro ⟨i,j⟩ hij
    simp only [I, Finset.mem_erase, Finset.mem_product, Finset.mem_range] at hij
    have hn : i ≠ p ∨ j ≠ p := by
      by_contra! h
      exact hij.1 (Prod.ext h.1 h.2)
    dsimp
    obtain ⟨_,hi,hj⟩ := hij
    omega

open AlgebraicCurve WeierstrassCurve Affine
open scoped Classical
variable {p : ℕ} [NeZero p] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation L Γ)

/-- The selected orientation is explicitly recorded. This statement needs no
separability theorem, no root multiplicity hypothesis, and no Galois action
assumptions on places. The two lifting statements use the FLT place type. -/
theorem rational_modular_place (hp : p.Prime) (hp2 : p ≠ 2) (data : ModularPolynomialData p)
    (hsymm : Symmetric data)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (Q : (E.toAffine.baseChange L).Point)
    (ho : addOrderOf Q = p)
    (hs : ∀ σ : L ≃ₐ[ℚ] L, ∃ k : ℕ, Point.map (W' := E.toAffine) σ.toAlgHom Q = k • Q)
    (hx : 1 < v (algebraMap ℚ L E.j))
    (hr : AtRoot data (algebraMap ℚ L E.j) (quotientJ E Q))
    (ex : Existence data) (un : Uniqueness data) :
    ∃ (a b : L) (x : Place L (modularFunctionFieldBar p)),
      ((a = algebraMap ℚ L E.j ∧ b = quotientJ E Q) ∨
       (a = quotientJ E Q ∧ b = algebraMap ℚ L E.j)) ∧
      1 < v a ∧ v b = v a ^ p ∧ x.deg = 1 ∧
      (∀ σ : L ≃ₐ[ℚ] L, arithmeticGalois (modularFunctionFieldFull p) σ • x = x) ∧
      0 < x.ord (jBar p - algebraMap L (M p) a) ∧
      0 < x.ord (jpBar p - algebraMap L (M p) b) := by
  obtain ⟨s,c,hshape,hb⟩ := shape_of_symmetric hp data hsymm
  exact of_stable_kernel_at_pole v hp hp2 data s c hshape hb hsymm E Q ho hs hx hr ex un

end
end StablePlace
