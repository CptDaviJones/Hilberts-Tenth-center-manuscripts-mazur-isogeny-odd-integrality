import Mathlib.RingTheory.Valuation.Basic

/-!
For a prime level n > 1, the three extreme terms of the classical
modular polynomial are X^(n+1), Y^(n+1), and -X^n Y^n. This file proves
the valuation consequence of that shape, with the remaining terms on
the right of the equality. No modular polynomial is constructed here.
The argument works even in residue characteristic n.
-/

namespace PrimeBranches

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ) {x y r : K} {n : ℕ}

private theorem big_branch (hn : 1 < n) (hx : 1 < v x) (hxy : v x ≤ v y)
    (hr : v r < v x ^ n * v y ^ n)
    (he : y ^ (n + 1) + x ^ (n + 1) = x ^ n * y ^ n + r) :
    v y = v x ^ n := by
  have xpos := zero_lt_one.trans hx
  have ypos := xpos.trans_le hxy
  have xsmall : v (x ^ (n + 1)) < v (x ^ n * y ^ n) := by
    rw [map_mul, map_pow, map_pow, map_pow, pow_succ]
    apply mul_lt_mul_of_pos_left _ (pow_pos xpos n)
    have h : v x ^ 1 < v x ^ n := pow_lt_pow_right₀ hx hn
    rw [pow_one] at h
    exact h.trans_le (pow_le_pow_left₀ xpos.le hxy n)
  have hc : v (x ^ n * y ^ n + r) = v (x ^ n * y ^ n) :=
    v.map_add_eq_of_lt_left (by simpa only [map_mul, map_pow] using hr)
  have eq : v (y ^ (n + 1)) = v (x ^ n * y ^ n) := by
    rw [eq_sub_iff_add_eq.mpr he, v.map_sub_eq_of_lt_left (xsmall.trans_eq hc.symm), hc]
  rw [map_mul, map_pow, map_pow, map_pow, pow_succ, mul_comm (v x ^ n)] at eq
  exact mul_left_cancel₀ (pow_pos ypos n).ne' eq

theorem branches (hn : 1 < n) (hx : 1 < v x)
    (s : Finset (ℕ × ℕ)) (a : ℕ × ℕ → K)
    (bounds : ∀ i ∈ s, i.1 ≤ n ∧ i.2 ≤ n ∧ (i.1 < n ∨ i.2 < n))
    (integral : ∀ i ∈ s, v (a i) ≤ 1)
    (he : x ^ (n + 1) + y ^ (n + 1) = x ^ n * y ^ n +
      ∑ i ∈ s, a i * (x ^ i.1 * y ^ i.2)) :
    v y = v x ^ n ∨ v x = v y ^ n := by
  have xpos := zero_lt_one.trans hx
  have coeff (i : ℕ × ℕ) (hi : i ∈ s) :
      v (a i * (x ^ i.1 * y ^ i.2)) ≤ v x ^ i.1 * v y ^ i.2 := by
    simp only [map_mul, map_pow]
    exact (mul_le_mul_of_nonneg_right (integral i hi) zero_le).trans_eq (one_mul _)
  let r := ∑ i ∈ s, a i * (x ^ i.1 * y ^ i.2)
  have hy : 1 < v y := by
    by_contra! h
    have hr : v r ≤ v x ^ n := by
      apply v.map_sum_le
      intro i hi
      apply (coeff i hi).trans
      have t := mul_le_mul (pow_le_pow_right₀ hx.le (bounds i hi).1)
        (pow_le_one₀ (n := i.2) zero_le h) zero_le zero_le
      exact t.trans_eq (mul_one _)
    have hc : v (x ^ n * y ^ n) ≤ v x ^ n := by
      rw [map_mul, map_pow, map_pow]
      exact (mul_le_mul_of_nonneg_left (pow_le_one₀ zero_le h) zero_le).trans_eq (mul_one _)
    have hv : v (y ^ (n + 1)) ≤ v x ^ n := by
      rw [map_pow]
      exact (pow_le_one₀ zero_le h).trans (one_le_pow₀ hx.le)
    have small : v (x ^ (n + 1)) ≤ v x ^ n := by
      rw [eq_sub_iff_add_eq.mpr he]
      exact v.map_sub_le (v.map_add_le hc hr) hv
    rw [map_pow] at small
    exact (pow_lt_pow_right₀ hx (Nat.lt_succ_self n)).not_ge small
  have ypos := zero_lt_one.trans hy
  have hr : v r < v x ^ n * v y ^ n := by
    apply v.map_sum_lt' (mul_pos (pow_pos xpos n) (pow_pos ypos n))
    intro i hi
    apply (coeff i hi).trans_lt
    obtain ⟨il,jl,ij⟩ := bounds i hi
    rcases ij with i'|j'
    · exact (mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hx i') (pow_pos ypos i.2)).trans_le
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy.le jl) zero_le)
    · exact (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hy j') (pow_pos xpos i.1)).trans_le
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx.le il) zero_le)
  rcases le_total (v x) (v y) with l|l
  · exact Or.inl (big_branch v hn hx l hr ((add_comm _ _).trans he))
  · rw [mul_comm (v x ^ n)] at hr
    rw [mul_comm (x ^ n)] at he
    exact Or.inr (big_branch v hn hy l hr he)

end PrimeBranches
