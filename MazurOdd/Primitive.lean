import MazurOdd.Weight
namespace CuspDisk.Shrink
noncomputable section
open PowerSeries Filter Topology
open scoped KaehlerDifferential PowerSeries.WithPiTopology
variable {p : ℕ} [hp : Fact p.Prime]

local instance : IsLinearTopology ℤ_[p] ℤ_[p] := linear_padic

variable {q : ℤ_[p]}

def atQ (hq : ‖q‖ < 1) : PS p →ₐ[ℤ_[p]] ℤ_[p] :=
  PowerSeries.aeval (a := q) (show HasEval q from tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq)

theorem atQ_series (hq : ‖q‖ < 1) (f : PS p) :
    HasSum (fun n : ℕ => ((coeff n f : ℤ_[p]) : ℚ_[p]) * (q : ℚ_[p]) ^ n) (atQ hq f : ℚ_[p]) := by
  have h : HasSum (fun n : ℕ => coeff n f * q ^ n) (atQ hq f) :=
    PowerSeries.hasSum_aeval (show HasEval q from tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq) f
  have c : Continuous (algebraMap ℤ_[p] ℚ_[p]) := continuous_subtype_val
  simpa only [Function.comp_def, map_mul, map_pow,PadicInt.algebraMap_apply] using
    h.map (algebraMap ℤ_[p] ℚ_[p]) c

def term (q : ℤ_[p]) (f : PS p) (n : ℕ) : ℚ_[p] :=
  ((coeff n f : ℤ_[p]) : ℚ_[p]) * (q : ℚ_[p])^n / (n : ℚ_[p])

theorem term_bound (q : ℤ_[p]) (f : PS p) (n : ℕ) :
    ‖term q f n‖ ≤ (n : ℝ) * (‖coeff n f‖ * ‖q‖ ^ n) := by
  unfold term
  rw [norm_div,norm_mul,norm_pow,← PadicInt.norm_def,← PadicInt.norm_def,div_eq_mul_inv,
    mul_comm _ (‖(n : ℚ_[p])‖⁻¹)]
  exact mul_le_mul_of_nonneg_right (FLTAudit.CuspLog.denominator_bound n) (by positivity)

theorem summable_term (hq : ‖q‖ < 1) (f : PS p) : Summable (term q f) := by
  have h : Summable (fun n : ℕ => (n : ℝ) * ‖q‖^n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖‖q‖‖ < 1 by simpa using hq)
  refine Summable.of_norm_bounded h ?_
  intro n
  exact (term_bound q f n).trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (by positivity) (PadicInt.norm_le_one _)) (by positivity))

def primitive (hq : ‖q‖ < 1) : PS p →+ ℚ_[p] :=
  AddMonoidHom.mk' (fun f => ∑' n : ℕ, term q f n) (by
    intro f g
    rw [← (summable_term hq f).tsum_add (summable_term hq g)]
    apply tsum_congr
    intro n
    simp [term,add_mul,add_div])

theorem primitive_eq (hq : ‖q‖ < 1) (f : PS p) :
    primitive hq f = ∑' n : ℕ, ((coeff n f : ℤ_[p]) : ℚ_[p]) * (q : ℚ_[p])^n / (n : ℚ_[p]) := rfl

theorem primitive_euler (hq : ‖q‖ < 1) (f : PS p) (hf : constantCoeff f = 0) :
    primitive hq (euler f) = (atQ hq f : ℚ_[p]) := by
  rw [primitive_eq,← (atQ_series hq f).tsum_eq]
  apply tsum_congr
  intro n
  rw [coeff_euler]
  by_cases hn : n = 0
  · simp [hn,coeff_zero_eq_constantCoeff,hf]
  · have hn' : (n : ℚ_[p]) ≠ 0 := by exact_mod_cast hn
    rw [PadicInt.coe_mul,PadicInt.coe_natCast]
    field_simp

theorem decay {n d : ℕ} (hd : 1 ≤ d) (h : d ≤ n) :
    (n:ℝ) * rho p ^ n ≤ (d:ℝ) * rho p ^ d := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast (hd.trans hn)
    rw [Nat.cast_succ,pow_succ',← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (show (n+1 : ℝ) * rho p ≤ n by
      nlinarith [rho_half p]) (pow_nonneg (rho_pos p).le n)).trans ih

/-- Coefficientwise depth d gains a factor d, at most, on integration. -/
theorem primitive_bound (hq : ‖q‖ < 1) (f : PS p) {d : ℕ} (hd : 1 ≤ d)
    (hw : W d f) : ‖primitive hq f‖ ≤ (d : ℝ) * rho p ^ d := by
  change ‖∑' n, term q f n‖ ≤ _
  apply IsUltrametricDist.norm_tsum_le_of_forall_le
  intro n
  have hq' := norm_le_rho hq
  have h := (term_bound q f n).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hq' n)
      (norm_nonneg _)) (Nat.cast_nonneg _))
  rcases le_total n d with hnd|hdn
  · exact h.trans (mul_le_mul (Nat.cast_le.mpr hnd) (hw n)
      (mul_nonneg (norm_nonneg _) (pow_nonneg (rho_pos p).le _)) (Nat.cast_nonneg _))
  · exact h.trans ((mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (pow_nonneg (rho_pos p).le _) (PadicInt.norm_le_one _))
      (Nat.cast_nonneg n)).trans (decay hd hdn))

end
end CuspDisk.Shrink
