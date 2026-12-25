import MazurOdd.PoleVal
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.AlgebraMap

namespace PoleDerivative
open Polynomial
noncomputable section

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ) {p : ℕ}

/-- An integral polynomial with the prime-level corner terms singled out. -/
def shape (N : ℕ) (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℤ) :
    Polynomial (Polynomial ℤ) :=
  C (X^(N+1)) + X^(N+1) - C (X^N) * X^N +
    ∑ t ∈ s, C (C (c t) * X^t.1) * X^t.2

theorem specialize (N : ℕ) (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℤ) (x : K) :
    (shape N s c).map (aeval (R := ℤ) x).toRingHom =
      C (x^(N+1)) + X^(N+1) - C (x^N) * X^N +
      ∑ t ∈ s, C ((c t : K) * x^t.1) * X^t.2 := by
  simp [shape, Polynomial.map_sum]

theorem evaluate (N : ℕ) (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℤ) (x y : K) :
    (shape N s c).eval₂ (aeval (R := ℤ) x).toRingHom y =
      x^(N+1) + y^(N+1) - x^N * y^N +
      ∑ t ∈ s, (c t : K) * (x^t.1 * y^t.2) := by
  rw [← eval_map, specialize]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C,
    eval_finsetSum, mul_assoc]

private lemma euler_monomial (a y : K) (m : ℕ) :
    y * (C a * X^m).derivative.eval y = m * (a * y^m) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [derivative_C_mul_X_pow, eval_mul, eval_C, eval_pow, eval_X, Nat.succ_sub_one,
      pow_succ]
    ring

theorem euler (N : ℕ) (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℤ) (x y : K) :
    y * ((shape N s c).map (aeval (R := ℤ) x).toRingHom).derivative.eval y =
    (↑(N+1 : ℕ) : K) * y^(N+1) - N * (x^N * y^N) +
      ∑ t ∈ s, (t.2 : K) * ((c t : K) * (x^t.1 * y^t.2)) := by
  have ht := euler_monomial (1 : K) y (N+1)
  rw [C_1, one_mul, one_mul] at ht
  rw [specialize, map_add, map_sub, map_add, derivative_C, zero_add, derivative_sum,
    eval_add, eval_sub, eval_finsetSum, mul_add, mul_sub, ht, euler_monomial, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [euler_monomial, mul_assoc]

lemma integer_bound (m : ℤ) : v (m : K) ≤ 1 := by
  have aux (n : ℕ) : v (n : K) ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact v.map_add_le ih (by simp)
  cases m with
  | ofNat n => simpa using aux n
  | negSucc n => simpa only [Int.cast_negSucc, v.map_neg, Nat.cast_add, Nat.cast_one] using aux (n+1)

theorem derivative_ne (hp : 1 < p) (x y : K) (hx : 1 < v x) (hxy : v x ≤ v y)
    (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℤ)
    (hs : ∀ t ∈ s, t.1 ≤ p ∧ t.2 ≤ p ∧ (t.1 < p ∨ t.2 < p))
    (hr : (shape p s c).eval₂ (aeval (R := ℤ) x).toRingHom y = 0) :
    ((shape p s c).map (aeval (R := ℤ) x).toRingHom).derivative.eval y ≠ 0 := by
  intro hd
  rw [evaluate] at hr
  apply PoleVal.euler_ne v p hp x y hx hxy s Prod.fst Prod.snd
    (fun t => (c t : K)) (fun t _ => integer_bound v (c t)) hs hr
  rw [← euler, hd, mul_zero]

end
end PoleDerivative
