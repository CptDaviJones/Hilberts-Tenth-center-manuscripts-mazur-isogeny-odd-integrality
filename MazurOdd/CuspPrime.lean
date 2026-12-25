import MazurOdd.CuspMax

noncomputable section
namespace FLTAudit.CuspLog

variable {p : ℕ} [hp : Fact p.Prime] {a : ℕ → ℚ_[p]} {z : ℚ_[p]}

def primeStep (N r : ℕ) (a : ℕ → ℚ_[p]) (n : ℕ) : ℚ_[p] :=
  a (r*n) + if r ∣ n ∧ r ≠ N then (r : ℚ_[p]) * a (n/r) else 0

def primeWord (N : ℕ) (w : List Nat.Primes) (a : ℕ → ℚ_[p]) : ℕ → ℚ_[p] :=
  w.foldl (fun b r => primeStep N r.val b) a

theorem primeStep_bound (N : ℕ) {r : ℕ} (hr : r.Prime) {B : ℝ} (hB : 0 < B)
    (hb : ∀ n : ℕ, 0 < n → ‖a n‖ ≤ B) :
    ∀ n : ℕ, 0 < n → ‖primeStep N r a n‖ ≤ B := by
  intro n hn
  unfold primeStep
  apply (Padic.nonarchimedean _ _).trans
  refine max_le (hb _ (Nat.mul_pos hr.pos hn)) ?_
  split
  · next h =>
      have hd1 : ‖(r : ℚ_[p])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := p) (r : ℤ)
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hd1).trans
        (hb _ (Nat.div_pos (Nat.le_of_dvd hn h.1) hr.pos))
  · simpa using hB.le

private theorem move_idx (N : ℕ) {r : ℕ} (hr : r.Prime) {n : ℕ} (hn : 0 < n)
    {B : ℝ} (hB : 0 < B) (ha : ‖a (r*n)‖ = B)
    (hsmall : ∀ i : ℕ, 0 < i → i < r*n → ‖a i‖ < B) :
    ‖primeStep N r a n‖ = B := by
  unfold primeStep
  have ht : ‖if r ∣ n ∧ r ≠ N then (r : ℚ_[p]) * a (n/r) else 0‖ < B := by
    split
    · next h =>
        have hd1 : ‖(r : ℚ_[p])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := p) (r : ℤ)
        rw [norm_mul]
        apply (mul_le_of_le_one_left (norm_nonneg _) hd1).trans_lt
        exact hsmall _ (Nat.div_pos (Nat.le_of_dvd hn h.1) hr.pos)
          ((Nat.div_le_self _ _).trans_lt (by simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt hn))
    · simpa using hB
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt (ha.symm ▸ ht)),
    ha, max_eq_left ht.le]

theorem reduce_idx (N : ℕ) {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 0 < m)
    (hb : ∀ n : ℕ, 0 < n → ‖a n‖ ≤ B) (hmB : ‖a m‖ = B) :
    ∃ w : List Nat.Primes, ‖primeWord N w a 1‖ = B ∧
       ∀ n : ℕ, 0 < n → ‖primeWord N w a n‖ ≤ B := by
  induction m using Nat.strong_induction_on generalizing a with
  | h m ih =>
    by_cases h1 : m = 1
    · subst m
      exact ⟨[], hmB, hb⟩
    by_cases he : ∃ i : ℕ, 0 < i ∧ i < m ∧ ‖a i‖ = B
    · obtain ⟨i,hi,him,hbi⟩ := he
      exact ih i him hi hb hbi
    obtain ⟨r, hr, hdiv⟩ := Nat.exists_prime_and_dvd h1
    have hn := Nat.div_pos (Nat.le_of_dvd hm hdiv) hr.pos
    have hlt := Nat.div_lt_self hm hr.one_lt
    have hidx : ‖primeStep N r a (m/r)‖ = B := by
      apply move_idx N hr hn hB
      · rwa [Nat.mul_div_cancel' hdiv]
      · rw [Nat.mul_div_cancel' hdiv]
        exact fun i hi him => lt_of_le_of_ne (hb i hi) (fun h => he ⟨i,hi,him,h⟩)
    obtain ⟨w, hw, hbw⟩ := ih (m/r) hlt hn (primeStep_bound N hr hB hb) hidx
    exact ⟨⟨r,hr⟩ :: w, hw, hbw⟩

theorem exists_primeWord_tsum_ne_zero (N : ℕ)
    (hp3 : 2 < p) (hz : ‖z‖ < 1) (hz0 : z ≠ 0)
    (hb : ∃ B : ℝ, ∀ n : ℕ, 0 < n → ‖a n‖ ≤ B)
    (hne : ∃ n : ℕ, 0 < n ∧ a n ≠ 0) :
    ∃ w : List Nat.Primes,
      (∑' n : ℕ, primeWord N w a n * z^n / (n : ℚ_[p])) ≠ 0 := by
  obtain ⟨m, hm, ha, hmax⟩ := exists_max_coeff hb hne
  have hB := norm_pos_iff.mpr ha
  obtain ⟨w, hw, hbw⟩ := reduce_idx N hB hm hmax rfl
  refine ⟨w, tsum_ne_zero hp3 hz hz0 ?_ ?_⟩
  · rwa [hw]
  · exact norm_pos_iff.mp (hw.symm ▸ hB)

end FLTAudit.CuspLog
