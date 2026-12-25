import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
namespace FLTAudit.CuspLog
open Filter
variable {p : ℕ} [hp : Fact p.Prime] {a : ℕ → ℚ_[p]} {z x : ℚ_[p]}

/-! On the open p-adic unit disk at odd primes, a primitive has exactly
the norm of its linear term provided the latter coefficient has maximal norm.
The index 0 is harmless since division by zero in a field gives zero in Lean.
No model of the Jacobian or comparison with an Abel–Jacobi logarithm is assumed. -/

theorem denominator_bound (n : ℕ) :
    ‖(n : ℚ_[p])‖⁻¹ ≤ (n : ℝ) := by
  by_cases hn : n = 0
  · simp [hn]
  have h : (n : ℚ_[p]) ≠ 0 := by exact_mod_cast hn
  rw [Padic.norm_eq_zpow_neg_valuation h, Padic.valuation_natCast, zpow_neg, inv_inv,
    zpow_natCast]
  rw [padicValNat_def hn]
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (pow_multiplicity_dvd p n)

theorem term_bound (ha : ∀ n : ℕ, 0 < n → ‖a n‖ ≤ ‖a 1‖) (z : ℚ_[p]) (n : ℕ) :
    ‖a n * z^n / (n : ℚ_[p])‖ ≤ ‖a 1‖ * ((n : ℝ) * ‖z‖^n) := by
  by_cases hn : n = 0
  · simp [hn]
  rw [norm_div, norm_mul, norm_pow, div_eq_mul_inv, mul_assoc, mul_comm (‖z‖ ^ n)]
  exact mul_le_mul (ha n (Nat.pos_of_ne_zero hn))
    (mul_le_mul_of_nonneg_right (denominator_bound n) (by positivity))
    (by positivity) (norm_nonneg _)

theorem summable (hz : ‖z‖ < 1) (ha : ∀ n : ℕ, 0 < n → ‖a n‖ ≤ ‖a 1‖) :
    Summable (fun n : ℕ => a n * z^n / (n : ℚ_[p])) := by
  have hr : ‖‖z‖‖ < 1 := by simpa using hz
  have h : Summable (fun n : ℕ => (n : ℝ) * ‖z‖^n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hr
  exact Summable.of_norm_bounded (h.mul_left ‖a 1‖) (term_bound ha z)

theorem small_radius (hp3 : 2 < p) (hz : ‖z‖ < 1) : ‖z‖ ≤ 1 / 3 := by
  by_cases h : z = 0
  · rw [h, norm_zero]; norm_num
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p from hp3)
  have h1 : (1 : ℝ) < p := by linarith
  rw [Padic.norm_eq_zpow_neg_valuation h] at hz ⊢
  have hv := (zpow_lt_one_iff_right₀ h1).mp hz
  calc
    _ ≤ (p : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ h1.le (by omega)
    _ ≤ _ := by
      rw [zpow_neg_one, one_div, inv_le_inv₀ (by linarith) (by norm_num)]
      exact h3

private theorem decay {r : ℝ} (hr : 0 < r) (hu : r ≤ 1 / 3)
    {n : ℕ} (hn : 2 ≤ n) : (n : ℝ)*r^n < r := by
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num
    nlinarith
  | succ n hn ih =>
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Nat.cast_succ, pow_succ', ← mul_assoc]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by nlinarith : ((n : ℝ) + 1) * r ≤ n)
      (by positivity)) ih

theorem norm_of_hasSum (hp3 : 2 < p) (hz : ‖z‖ < 1)
    (ha : ∀ n : ℕ, 0 < n → ‖a n‖ ≤ ‖a 1‖)
    (hs : HasSum (fun n : ℕ => a n * z^n / (n : ℚ_[p])) x) :
    ‖x‖ = ‖a 1‖ * ‖z‖ := by
  by_cases hz0 : z = 0
  · subst z
    have hh : HasSum (fun n : ℕ => a n * (0 : ℚ_[p])^n / (n : ℚ_[p])) 0 := by
      apply hasSum_zero.congr_fun
      intro n
      by_cases hn : n = 0 <;> simp [hn]
    simp [hs.unique hh]
  by_cases ha0 : a 1 = 0
  · have hh : HasSum (fun n : ℕ => a n * z^n / (n : ℚ_[p])) 0 := by
      apply hasSum_zero.congr_fun
      intro n
      by_cases hn : n = 0
      · simp [hn]
      have h : a n = 0 := by simpa [ha0] using ha n (Nat.pos_of_ne_zero hn)
      simp [h]
    simp [hs.unique hh, ha0]
  apply tendsto_nhds_unique_of_eventuallyEq hs.tendsto_sum_nat.norm tendsto_const_nhds
  apply eventually_atTop.2
  refine ⟨2, fun n hn => ?_⟩
  change ‖∑ i ∈ Finset.range n, a i * z^i / (i : ℚ_[p])‖ = ‖a 1‖ * ‖z‖
  induction n, hn using Nat.le_induction with
  | base => simp [Finset.sum_range_succ, norm_mul]
  | succ n hn ih =>
    have ht := (term_bound ha z n).trans_lt (mul_lt_mul_of_pos_left
      (decay (norm_pos_iff.mpr hz0) (small_radius hp3 hz) hn) (norm_pos_iff.mpr ha0))
    rw [Finset.sum_range_succ, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (ne_of_gt (ih.symm ▸ ht)), ih, max_eq_left ht.le]


theorem ne_zero (hp3 : 2 < p) (hz : ‖z‖ < 1) (hz0 : z ≠ 0)
    (ha : ∀ n : ℕ, 0 < n → ‖a n‖ ≤ ‖a 1‖) (ha0 : a 1 ≠ 0)
    (hs : HasSum (fun n : ℕ => a n * z^n / (n : ℚ_[p])) x) :
    x ≠ 0 := by
  apply norm_pos_iff.mp
  rw [norm_of_hasSum hp3 hz ha hs]
  exact mul_pos (norm_pos_iff.mpr ha0) (norm_pos_iff.mpr hz0)

theorem tsum_ne_zero (hp3 : 2 < p) (hz : ‖z‖ < 1) (hz0 : z ≠ 0)
    (ha : ∀ n : ℕ, 0 < n → ‖a n‖ ≤ ‖a 1‖) (ha0 : a 1 ≠ 0) :
    (∑' n : ℕ, a n * z^n / (n : ℚ_[p])) ≠ 0 :=
  ne_zero hp3 hz hz0 ha ha0 (summable hz ha).hasSum

end FLTAudit.CuspLog
