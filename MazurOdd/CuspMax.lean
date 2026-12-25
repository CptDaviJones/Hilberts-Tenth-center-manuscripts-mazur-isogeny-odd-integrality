import MazurOdd.CuspLog
import Mathlib.Data.Int.LeastGreatest

noncomputable section
namespace FLTAudit.CuspLog
variable {p : ℕ} [hp : Fact p.Prime] {a : ℕ → ℚ_[p]} {z x : ℚ_[p]}

/-- A bounded nonzero sequence of positive Fourier coefficients over ℚ_p
has one of maximal norm, even without any decay assumption. -/
theorem exists_max_coeff
    (hb : ∃ B : ℝ, ∀ n : ℕ, 0 < n → ‖a n‖ ≤ B)
    (hne : ∃ n : ℕ, 0 < n ∧ a n ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ a m ≠ 0 ∧ ∀ n : ℕ, 0 < n → ‖a n‖ ≤ ‖a m‖ := by
  obtain ⟨B,hB⟩ := hb
  obtain ⟨k,hk,hk0⟩ := hne
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt B hp1
  let P (e : ℤ) := ∃ n : ℕ, 0 < n ∧ a n ≠ 0 ∧ -(a n).valuation = e
  have hP : ∃ b : ℤ, ∀ e : ℤ, P e → e ≤ b := by
    refine ⟨i, ?_⟩
    rintro e ⟨n,hn,hn0,rfl⟩
    apply (zpow_le_zpow_iff_right₀ hp1).mp
    rw [← Padic.norm_eq_zpow_neg_valuation hn0, zpow_natCast]
    exact (hB n hn).trans hi.le
  obtain ⟨e, ⟨m,hm,hm0,rfl⟩, hmax⟩ :=
    Int.exists_greatest_of_bdd hP ⟨_, k, hk, hk0, rfl⟩
  refine ⟨m,hm,hm0,fun n hn => ?_⟩
  by_cases hn0 : a n = 0
  · rw [hn0, norm_zero]; exact norm_nonneg _
  rw [Padic.norm_eq_zpow_neg_valuation hn0, Padic.norm_eq_zpow_neg_valuation hm0]
  exact zpow_le_zpow_right₀ hp1.le (hmax _ ⟨n, hn, hn0, rfl⟩)


/-- Weight two, trivial character. The gcd restriction includes powers of
the level prime via the U operator. Only the coefficient formula is used. -/
def hecke (N m : ℕ) (a : ℕ → ℚ_[p]) (n : ℕ) : ℚ_[p] :=
  ∑ d ∈ (Nat.gcd m n).divisors.filter (fun d => Nat.Coprime d N),
    (d : ℚ_[p]) * a (m*n/d^2)

theorem hecke_one (N m : ℕ) (a : ℕ → ℚ_[p]) :
    hecke N m a 1 = a m := by
  simp [hecke, Finset.filter_singleton]

theorem hecke_bound (N : ℕ) {m : ℕ} (hm : 0 < m)
    (hmax : ∀ n : ℕ, 0 < n → ‖a n‖ ≤ ‖a m‖) :
    ∀ n : ℕ, 0 < n → ‖hecke N m a n‖ ≤ ‖hecke N m a 1‖ := by
  intro n hn
  rw [hecke_one, hecke]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) ?_
  intro d hd
  obtain ⟨hdd, h0⟩ := Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdd (Nat.pos_of_ne_zero h0)
  have hdm := Nat.le_of_dvd hm (hdd.trans (Nat.gcd_dvd_left m n))
  have hdn := Nat.le_of_dvd hn (hdd.trans (Nat.gcd_dvd_right m n))
  have hi : 0 < m*n / d^2 := by
    rw [sq]
    exact Nat.div_pos (Nat.mul_le_mul hdm hdn) (Nat.mul_pos hdpos hdpos)
  have hd1 : ‖(d : ℚ_[p])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := p) (d : ℤ)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hd1).trans (hmax _ hi)

theorem exists_hecke_tsum_ne_zero (N : ℕ)
    (hp3 : 2 < p) (hz : ‖z‖ < 1) (hz0 : z ≠ 0)
    (hb : ∃ B : ℝ, ∀ n : ℕ, 0 < n → ‖a n‖ ≤ B)
    (hne : ∃ n : ℕ, 0 < n ∧ a n ≠ 0) :
    ∃ m : ℕ, 0 < m ∧
      (∑' n : ℕ, hecke N m a n * z^n / (n : ℚ_[p])) ≠ 0 := by
  obtain ⟨m, hm, ha, hmax⟩ := exists_max_coeff hb hne
  refine ⟨m, hm, tsum_ne_zero hp3 hz hz0 (hecke_bound N hm hmax) ?_⟩
  rwa [hecke_one]

end FLTAudit.CuspLog
