import MazurOdd.PoleDerivative
import Mathlib.NumberTheory.Padics.WithVal
import Mathlib.Analysis.SpecificLimits.Normed

/-! Uniqueness on the large branch via the reciprocal variable. No Hensel
hypothesis and no exclusion of the residue characteristic dividing the level. -/
namespace CuspDisk
noncomputable section
open PoleDerivative
variable {p : ℕ} [hp : Fact p.Prime]

private theorem diff_pow_le {b d : ℚ_[p]} (hb : ‖b‖ ≤ 1) (hd : ‖d‖ ≤ 1) (k : ℕ) :
    ‖b^k - d^k‖ ≤ ‖b-d‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show b^(k+1)-d^(k+1) = b * (b^k - d^k) + (b-d)*d^k by ring]
    apply (Padic.nonarchimedean _ _).trans
    rw [norm_mul,norm_mul,norm_pow]
    exact max_le ((mul_le_of_le_one_left (norm_nonneg _) hb).trans ih)
      (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hd))

private theorem sum_bound {ι : Type*} (s : Finset ι) (f : ι → ℚ_[p])
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ i ∈ s, ‖f i‖ ≤ B) : ‖∑ i ∈ s, f i‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact (Padic.nonarchimedean _ _).trans
      (max_le (h x (Finset.mem_insert_self _ _))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

variable {N : ℕ} {S : Finset (ℕ × ℕ)} {c : ℕ × ℕ → ℤ}
    {a b d : ℚ_[p]}

private theorem reverse_eq (hb0 : b ≠ 0)
    (hs : ∀ t ∈ S, t.2 ≤ N)
    (hr : (shape N S c).eval₂ (Polynomial.aeval (R := ℤ) a).toRingHom b = 0) :
    b - a^N = -(a^(N+1) * b⁻¹^N +
      ∑ t ∈ S, ((c t : ℚ_[p]) * a^t.1) * b⁻¹^(N-t.2)) := by
  rw [evaluate] at hr
  have tdiv (k : ℕ) (hk : k ≤ N) : (b⁻¹)^(N-k) * b^N = b^k := by
    conv_lhs => rhs; rw [← Nat.sub_add_cancel hk,pow_add]
    rw [inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ hb0)]
  apply mul_right_cancel₀ (pow_ne_zero N hb0)
  rw [neg_mul, add_mul,Finset.sum_mul, mul_assoc,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hb0),
    mul_one]
  have hsum : (∑ t ∈ S, (c t : ℚ_[p]) * a ^ t.1 * (b⁻¹) ^ (N - t.2) * b ^ N) =
      ∑ t ∈ S, (c t : ℚ_[p]) * (a^t.1*b^t.2) := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [mul_assoc _ ((b⁻¹)^_) _,tdiv _ (hs t ht),mul_assoc]
  rw [hsum]
  linear_combination hr

theorem large_unique (hN : 1 < N) (ha : 1 < ‖a‖)
    (hs : ∀ t ∈ S, t.1 ≤ N ∧ t.2 ≤ N ∧ (t.1 < N ∨ t.2 < N))
    (hb : ‖b‖ = ‖a‖^N) (hd : ‖d‖ = ‖a‖^N)
    (hr : (shape N S c).eval₂ (Polynomial.aeval (R := ℤ) a).toRingHom b = 0)
    (hr' : (shape N S c).eval₂ (Polynomial.aeval (R := ℤ) a).toRingHom d = 0) :
    b = d := by
  have hpos : 0 < ‖a‖ := zero_lt_one.trans ha
  have hR : 1 < ‖a‖^N := one_lt_pow₀ ha (by omega)
  have hb0 : b ≠ 0 := norm_pos_iff.mp (by rw [hb]; exact zero_lt_one.trans hR)
  have hd0 : d ≠ 0 := norm_pos_iff.mp (by rw [hd]; exact zero_lt_one.trans hR)
  have hb' : ‖b⁻¹‖ ≤ 1 := by rw [norm_inv,hb]; exact (inv_lt_one_of_one_lt₀ hR).le
  have hd' : ‖d⁻¹‖ ≤ 1 := by rw [norm_inv,hd]; exact (inv_lt_one_of_one_lt₀ hR).le
  let B := ‖a‖^(N+1) * ‖b⁻¹ - d⁻¹‖
  have hh (A : ℚ_[p]) (hA : ‖A‖ ≤ ‖a‖^(N+1)) (k : ℕ) :
      ‖A * (b⁻¹)^k - A * (d⁻¹)^k‖ ≤ B := by
    rw [← mul_sub,norm_mul]
    exact mul_le_mul hA (diff_pow_le hb' hd' k) (norm_nonneg _) (by positivity)
  have hbd : ‖b - d‖ ≤ B := by
    have hs' := fun t ht => (hs t ht).2.1
    rw [← sub_sub_sub_cancel_right b d (a^N),reverse_eq hb0 hs' hr,
      reverse_eq hd0 hs' hr',neg_sub_neg, norm_sub_rev,
      add_sub_add_comm,← Finset.sum_sub_distrib]
    apply (Padic.nonarchimedean _ _).trans
    apply max_le (hh _ (by rw [norm_pow]) N)
    apply sum_bound _ _ (by unfold B; positivity)
    intro t ht
    apply hh
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_left (by positivity) (Padic.norm_int_le_one _)).trans
      (pow_le_pow_right₀ ha.le (Nat.le_succ_of_le (hs t ht).1))
  have hi : ‖b⁻¹ - d⁻¹‖ = ‖b-d‖ / (‖a‖ ^ N * ‖a‖ ^ N) := by
    rw [show b⁻¹ - d⁻¹ = (d-b)/(b*d) by field_simp, norm_div,norm_mul,hb,hd,norm_sub_rev]
  by_contra hne
  have hdiff : 0 < ‖b-d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  apply (not_lt_of_ge hbd)
  unfold B
  rw [hi,← mul_div_assoc,div_lt_iff₀ (by positivity),← pow_add,mul_comm _ ‖b-d‖]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ ha (by omega)) hdiff

end
end CuspDisk
