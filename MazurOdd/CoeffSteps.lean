import MazurOdd.CuspPrime
import Theorems.Thm_ModularCurve_coeff_diffQExpBar_heckeDiffBar_of_dvd
import Theorems.Thm_ModularCurve_coeff_diffQExpBar_heckeDiffBar_of_not_dvd
import Theorems.Thm_ModularCurve_heckeBetaBarIntegral_of_prime
/-! Prime Hecke recurrences commute on arbitrary sequences.
No integrality or regularity of the algebraic differential is needed. -/
noncomputable section
namespace CuspDisk.Steps
open ModularCurve FLTAudit.CuspLog
variable {K : Type} [Field K] {N : ℕ}

def up (r : Nat.Primes) : (ℕ → K) →+ (ℕ → K) :=
  AddMonoidHom.mk' (fun a n => a (r.val*n)) (fun _ _ => rfl)

def down (N : ℕ) (r : Nat.Primes) : (ℕ → K) →+ (ℕ → K) :=
  AddMonoidHom.mk' (fun a n => if r.val ∣ n ∧ r.val ≠ N then (r.val : K) * a (n/r.val) else 0)
    (fun a b => by funext n; simp only [Pi.add_apply]; split <;> simp [mul_add])

def step (N : ℕ) (r : Nat.Primes) : (ℕ → K) →+ (ℕ → K) := up r + down N r

theorem up_down (r s : Nat.Primes) (hrs : r ≠ s) (a : ℕ → K) :
    up r (down N s a) = down N s (up r a) := by
  funext n
  have h : ¬ s.val ∣ r.val := fun e => hrs (Subtype.ext
    ((Nat.prime_dvd_prime_iff_eq s.2 r.2).mp e).symm)
  change (if s.val ∣ r.val * n ∧ s.val ≠ N then (s.val : K) * a (r.val * n / s.val) else 0) =
    (if s.val ∣ n ∧ s.val ≠ N then (s.val : K) * a (r.val * (n / s.val)) else 0)
  simp only [s.2.dvd_mul,h,false_or]
  split
  · next e =>
    obtain ⟨k,hk⟩ := e.1
    rw [hk,mul_left_comm r.val s.val,Nat.mul_div_cancel_left _ s.2.pos,
      Nat.mul_div_cancel_left _ s.2.pos]
  · rfl

theorem down_down (r s : Nat.Primes) (a : ℕ → K) :
    down N r (down N s a) = down N s (down N r a) := by
  funext n
  have h (u v : Nat.Primes) (h : u.val ∣ n) :
      v.val ∣ n / u.val ↔ u.val * v.val ∣ n := by
    obtain ⟨k,rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ u.2.pos,mul_dvd_mul_iff_left u.2.ne_zero]
  simp only [down,AddMonoidHom.mk'_apply]
  split_ifs with h₁ h₂ h₃ h₄ <;> try simp only [mul_zero] <;> try rfl
  all_goals
    try rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,mul_comm r.val s.val,mul_left_comm]
  all_goals
    first
    | have d := (h r s h₁.1).mp h₂.1
      have e := dvd_trans (dvd_mul_left s.val r.val) d
      have f := (h s r e).mpr (by rwa [mul_comm])
      tauto
    | have d := (h s r (by tauto)).mp (by tauto)
      have e := dvd_trans (dvd_mul_left r.val s.val) d
      have f := (h r s e).mpr (by rwa [mul_comm])
      tauto

theorem commute (r s : Nat.Primes) (a : ℕ → K) :
    step N r (step N s a) = step N s (step N r a) := by
  by_cases h : r = s
  · rw [h]
  have u : up r (up s a) = up s (up r a) := by
    funext n
    exact congrArg a (mul_left_comm s.val r.val n)
  simp only [step,AddMonoidHom.add_apply,map_add,u,up_down r s h,up_down s r (Ne.symm h),
    down_down (N := N) r s]
  abel

theorem coeff_step [Fact N.Prime] (r : Nat.Primes)
    (w : KaehlerDifferential (AlgebraicClosure ℚ) (modularFunctionFieldBar N))
    (i : AlgebraicClosure ℚ →+* K) :
    (fun n : ℕ => i ((diffQExpBar N (heckeDiffBar N r w)).coeff n)) =
      step N r (fun n : ℕ => i ((diffQExpBar N w).coeff n)) := by
  obtain ⟨r,hr⟩ := r
  let : Fact r.Prime := ⟨hr⟩
  funext n
  have hd := Nat.prime_dvd_prime_iff_eq hr (Fact.out : N.Prime)
  simp only [step,up,down,AddMonoidHom.add_apply,AddMonoidHom.mk'_apply,Pi.add_apply]
  by_cases h : r ∣ N
  · rw [coeff_diffQExpBar_heckeDiffBar_of_dvd N r h,
      if_neg (fun e => e.2 (hd.mp h)),add_zero,Nat.cast_mul,mul_comm (r : ℤ)]
  · rw [coeff_diffQExpBar_heckeDiffBar_of_not_dvd N r h (heckeBetaBarIntegral_of_prime _ _ _),
      map_add,map_mul,map_natCast,Nat.cast_mul,mul_comm (r : ℤ)]
    have he := mt hd.mpr h
    simp only [he,ne_eq,not_false_eq_true,and_true,Int.natCast_dvd_natCast,Int.natCast_div]
    split <;> simp

end CuspDisk.Steps
