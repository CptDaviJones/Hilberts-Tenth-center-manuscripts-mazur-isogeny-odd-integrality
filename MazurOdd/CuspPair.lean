import MazurOdd.CuspPrime
import Mathlib.GroupTheory.OrderOfElement

noncomputable section
namespace FLTAudit.CuspLog
variable {p : ℕ} [hp : Fact p.Prime] {a : ℕ → ℚ_[p]} {z : ℚ_[p]}
variable {A : Type*} [AddCommGroup A]

theorem vanish_on_torsion (L : A →+ ℚ_[p]) {D : A} (h : IsOfFinAddOrder D) :
    L D = 0 := by
  obtain ⟨m,hm,hm0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp h
  have ha := congrArg L hm0
  rw [map_nsmul, map_zero, nsmul_eq_mul] at ha
  exact (mul_eq_zero.mp ha).resolve_left (by exact_mod_cast hm.ne')

/-- P may encode that d is a Hecke translate of a fixed divisor class at
the chosen cusp and that b is the expansion of the corresponding pullback.
No uniqueness of the translating operator or coefficients is needed. -/
theorem nontorsion_of_pair (N : ℕ) {D : A} (T : Nat.Primes → A →+ A)
    (L : A →+ ℚ_[p]) (P : A → (ℕ → ℚ_[p]) → Prop)
    (hp3 : 2 < p) (hz : ‖z‖ < 1) (hz0 : z ≠ 0)
    (hb : ∃ B : ℝ, ∀ n : ℕ, 0 < n → ‖a n‖ ≤ B)
    (hne : ∃ n : ℕ, 0 < n ∧ a n ≠ 0)
    (hD : P D a)
    (hstep : ∀ (d : A) (b : ℕ → ℚ_[p]) (r : Nat.Primes),
      P d b → P (T r d) (primeStep N r.val b))
    (hlog : ∀ d b, P d b → HasSum (fun n : ℕ => b n * z^n / (n : ℚ_[p])) (L d)) :
    ¬IsOfFinAddOrder D := by
  intro htor
  obtain ⟨w, hw⟩ := exists_primeWord_tsum_ne_zero N hp3 hz hz0 hb hne
  have hreach : ∀ (v : List Nat.Primes) (d : A) (b : ℕ → ℚ_[p]), P d b →
      IsOfFinAddOrder d → ∃ d' : A, P d' (primeWord N v b) ∧ IsOfFinAddOrder d' := by
    intro v
    induction v with
    | nil => exact fun d b h hd => ⟨d,h,hd⟩
    | cons r rs ih =>
      intro d b h hd
      apply ih _ _ (hstep _ _ r h)
      obtain ⟨m,hm,hmd⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hd
      refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm, ?_⟩
      rw [← map_nsmul, hmd, map_zero]
  obtain ⟨d,hd,hfd⟩ := hreach w D a hD htor
  exact hw ((hlog _ _ hd).tsum_eq.trans (vanish_on_torsion L hfd))

end FLTAudit.CuspLog
