import MazurOdd.DiskEval
import MazurOdd.CuspLog
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.Kaehler.Basic

namespace CuspDisk.Shrink
noncomputable section
open PowerSeries Filter Topology
open scoped KaehlerDifferential PowerSeries.WithPiTopology
variable {p : ℕ} [hp : Fact p.Prime]
abbrev PS (p : ℕ) [Fact p.Prime] := PowerSeries ℤ_[p]

/-! Filtration by powers of the Gauss norm at radius |p|. -/
def rho (p : ℕ) [Fact p.Prime] : ℝ := ‖(p : ℤ_[p])‖
theorem rho_pos (p : ℕ) [h : Fact p.Prime] : 0 < rho p := by
  rw [rho,PadicInt.norm_p]
  exact inv_pos.mpr (by exact_mod_cast h.out.pos)
theorem rho_half (p : ℕ) [h : Fact p.Prime] : rho p ≤ 1 / 2 := by
  rw [rho,PadicInt.norm_p,one_div]
  apply (inv_le_inv₀ (by exact_mod_cast h.out.pos) (by norm_num)).mpr
  exact_mod_cast h.out.two_le
theorem rho_lt (p : ℕ) [h : Fact p.Prime] : rho p < 1 :=
  (rho_half p).trans_lt (by norm_num)

theorem norm_le_rho {q : ℤ_[p]} (hq : ‖q‖ < 1) : ‖q‖ ≤ rho p := by
  obtain ⟨y,hy⟩ := (PadicInt.norm_lt_one_iff_dvd q).mp hq
  rw [hy,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)

def W (k : ℕ) (f : PS p) : Prop := ∀ n : ℕ, ‖coeff n f‖ * rho p ^ n ≤ rho p ^ k
variable {k j : ℕ} {f g : PS p}

theorem wt0 (f : PS p) : W 0 f := by
  intro n
  rw [pow_zero]
  exact (mul_le_of_le_one_left (pow_nonneg (rho_pos p).le _) (PadicInt.norm_le_one _)).trans
    (pow_le_one₀ (rho_pos p).le (rho_lt p).le)

theorem W.mono (h : W k f) (hj : j ≤ k) : W j f :=
  fun n => (h n).trans (pow_le_pow_of_le_one (rho_pos p).le (rho_lt p).le hj)

theorem W.add (h : W k f) (h' : W k g) : W k (f + g) := by
  intro n
  rw [map_add]
  apply (mul_le_mul_of_nonneg_right (PadicInt.nonarchimedean _ _)
    (pow_nonneg (rho_pos p).le _)).trans
  rw [max_mul_of_nonneg _ _ (pow_nonneg (rho_pos p).le _)]
  exact max_le (h n) (h' n)

theorem W.mul (h : W k f) (h' : W j g) : W (k+j) (f * g) := by
  intro n
  rw [coeff_mul,← le_div_iff₀ (pow_pos (rho_pos p) _)]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (div_nonneg (pow_nonneg (rho_pos p).le _) (pow_nonneg (rho_pos p).le _))
  intro t ht
  have he : t.1 + t.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp ht
  rw [le_div_iff₀ (pow_pos (rho_pos p) _),norm_mul,← he,pow_add,pow_add,
    mul_mul_mul_comm]
  exact mul_le_mul (h _) (h' _) (mul_nonneg (norm_nonneg _) (pow_nonneg (rho_pos p).le _))
    (pow_nonneg (rho_pos p).le _)

theorem wt1 (h : constantCoeff f = 0) : W 1 f := by
  rintro (_|n)
  · rw [coeff_zero_eq_constantCoeff,h,norm_zero,zero_mul]
    exact (pow_pos (rho_pos p) _).le
  · exact (mul_le_of_le_one_left (pow_nonneg (rho_pos p).le _) (PadicInt.norm_le_one _)).trans
      (pow_le_pow_of_le_one (rho_pos p).le (rho_lt p).le (Nat.succ_pos n))

theorem W.pmul (h : W k f) : W (k+1) ((p : PS p)*f) := by
  intro n
  rw [← map_natCast (PowerSeries.C (R := ℤ_[p])) p,coeff_C_mul,norm_mul,mul_assoc,pow_succ']
  exact mul_le_mul_of_nonneg_left (h _) (rho_pos p).le

def euler (f : PS p) : PS p := X * derivative ℤ_[p] f

theorem coeff_euler (f : PS p) (n : ℕ) :
    coeff n (euler f) = coeff n f * (n : ℤ_[p]) := by
  unfold euler
  cases n
  · rw [coeff_zero_X_mul,Nat.cast_zero,mul_zero]
  · rw [coeff_succ_X_mul,coeff_derivative,Nat.cast_succ]

theorem W.euler (h : W k f) : W k (Shrink.euler f) := by
  intro n
  rw [coeff_euler,norm_mul]
  exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _)
    (PadicInt.norm_le_one _)) (pow_nonneg (rho_pos p).le _)).trans (h n)

end
end CuspDisk.Shrink
