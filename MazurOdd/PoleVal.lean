import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Tactic.LinearCombination

namespace PoleVal
variable {K Γ ι : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ)

private lemma nat_le (n : ℕ) : v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (v.map_add _ _).trans (max_le ih (by simp))

/-- If the first monomial remaining after applying y∂y−(N+1) has strictly
larger norm than the others, the resulting expression cannot vanish. -/
theorem isolate (N : ℕ) (hN : 1 < N) (x y : K) (hx : 1 < v x) (hxy : v x ≤ v y)
    (s : Finset ι) (i j : ι → ℕ) (c : ι → K)
    (hc : ∀ t ∈ s, v (c t) ≤ 1)
    (hs : ∀ t ∈ s, i t ≤ N ∧ j t ≤ N ∧ (i t < N ∨ j t < N)) :
    x^N * y^N ≠ (↑(N+1 : ℕ) : K) * x^(N+1)
      + ∑ t ∈ s, c t * (x^(i t) * y^(j t)) := by
  have hy := hx.trans_le hxy
  have xp := zero_lt_one.trans hx
  have yp := zero_lt_one.trans hy
  have h₁ : v ((↑(N+1 : ℕ) : K) * x^(N+1)) < v x ^ N * v y ^ N := by
    rw [map_mul,map_pow]
    refine lt_of_le_of_lt (mul_le_of_le_one_left (pow_pos xp _).le (nat_le v _)) ?_
    rw [pow_succ]
    exact mul_lt_mul_of_pos_left (hxy.trans_lt (by simpa using pow_lt_pow_right₀ hy hN))
      (pow_pos xp _)
  have h₂ : v (∑ t ∈ s, c t * (x^(i t) * y^(j t))) < v x ^ N * v y ^ N := by
    apply v.map_sum_lt' (mul_pos (pow_pos xp _) (pow_pos yp _))
    intro t ht
    rw [map_mul,map_mul,map_pow,map_pow]
    refine lt_of_le_of_lt (mul_le_of_le_one_left
      (mul_pos (pow_pos xp _) (pow_pos yp _)).le (hc t ht)) ?_
    obtain ⟨hi,hj,hij⟩ := hs t ht
    rcases hij with h|h
    · exact (mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hx h) (pow_pos yp _)).trans_le
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy.le hj) (pow_pos xp _).le)
    · exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx.le hi) (pow_pos yp _).le).trans_lt
        (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hy h) (pow_pos xp _))
  intro he
  have h := (v.map_add _ _).trans_lt (max_lt h₁ h₂)
  rw [← he,map_mul,map_pow,map_pow] at h
  exact lt_irrefl _ h

/-- For the stated support and unit corner coefficient, the logarithmic
derivative in y is nonzero at any pole ordered by v x ≤ v y. The displayed
conclusion is the expanded expression y∂yΦ(x,y). -/
theorem euler_ne (N : ℕ) (hN : 1 < N) (x y : K) (hx : 1 < v x) (hxy : v x ≤ v y)
    (s : Finset ι) (i j : ι → ℕ) (c : ι → K)
    (hc : ∀ t ∈ s, v (c t) ≤ 1)
    (hs : ∀ t ∈ s, i t ≤ N ∧ j t ≤ N ∧ (i t < N ∨ j t < N))
    (hφ : x^(N+1) + y^(N+1) - x^N * y^N +
      ∑ t ∈ s, c t * (x^(i t) * y^(j t)) = 0) :
    (↑(N+1 : ℕ) : K) * y^(N+1) - N * (x^N * y^N) +
      ∑ t ∈ s, (j t : K) * (c t * (x^(i t) * y^(j t))) ≠ 0 := by
  intro hd
  let d := fun t => (↑(N+1-j t : ℕ) : K) * c t
  have hb (t) (ht : t ∈ s) : v (d t) ≤ 1 := by
    unfold d
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le (nat_le v _)).trans (hc t ht)
  apply isolate v N hN x y hx hxy s i j d hb hs
  have he : (∑ t ∈ s, d t * (x^(i t) * y^(j t))) =
      (↑(N+1 : ℕ) : K) * (∑ t ∈ s, c t * (x^(i t) * y^(j t))) -
      ∑ t ∈ s, (j t : K) * (c t * (x^(i t) * y^(j t))) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    unfold d
    rw [Nat.cast_sub ((hs t ht).2.1.trans (Nat.le_succ N)), sub_mul, sub_mul, mul_assoc,
      mul_assoc]
  rw [he]
  simp only [Nat.cast_add, Nat.cast_one] at hd ⊢
  linear_combination hd - ((N:K)+1)*hφ

end PoleVal
