import Mathlib.Tactic.Linarith
import Definitions.Def_ModularCurve_MazurStepThreeInputs
namespace StablePlace
open ModularCurve HahnSeries
noncomputable section

variable {p : ℕ} [NeZero p]
private theorem qN_coeff (p : ℕ) [NeZero p] (j : ℕ) :
    ((jqN p)^j).coeff ((p:ℤ)*(-(j:ℤ))) = 1 := by
  rw [jqN, ← map_pow, qExpand_coeff_mul, coeff_jq_pow_self]

private theorem qN_ord (p : ℕ) [NeZero p] (j : ℕ) :
    ((jqN p)^j).order = (p:ℤ)*(-(j:ℤ)) := by
  have hn := (qN_coeff p j).trans_ne one_ne_zero
  apply le_antisymm (order_le_of_coeff_ne_zero hn)
  by_contra! h
  have hp : (0 : ℤ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  apply (coeff_order_eq_zero.not.mpr (ne_zero_of_coeff_ne_zero hn))
  generalize he : (jqN p ^ j).order = k at h ⊢
  rw [jqN, ← map_pow]
  by_cases hd : (p:ℤ) ∣ k
  · obtain ⟨m,rfl⟩ := hd
    rw [qExpand_coeff_mul]
    exact coeff_jq_pow_of_lt ((mul_lt_mul_iff_right₀ hp).mp h)
  exact qExpand_coeff_of_not_dvd p _ hd

private theorem q_ord (i : ℕ) : (jq^i).order = -(i:ℤ) := by
  simpa only [jqN_one,Nat.cast_one,one_mul] using qN_ord 1 i

private theorem q_terms (p : ℕ) [NeZero p] (i j : ℕ) :
    (jq^i * jqN p^j).coeff (-(i:ℤ)+(p:ℤ)*(-(j:ℤ))) = 1 := by
  have h := coeff_mul_order_add_order (jq^i) (jqN p^j)
  rw [leadingCoeff_eq,leadingCoeff_eq,q_ord,qN_ord,coeff_jq_pow_self,qN_coeff,one_mul] at h
  exact h

theorem leading_corner (hp : p.Prime) (c : ℕ × ℕ → ℤ)
    (h : jq^(p+1) + jqN p^(p+1) - jq^p * jqN p^p +
      ∑ t ∈ Finset.range (p+1) ×ˢ Finset.range (p+1),
        (c t : LaurentSeries ℚ) * (jq^t.1 * jqN p^t.2) = 0) : c (p,p) = 0 := by
  let k := (p:ℤ)*(-((p+1 : ℕ):ℤ))
  have hk : k = -(p:ℤ)+(p:ℤ)*(-(p:ℤ)) := by unfold k; push_cast; ring
  have hp' : (1:ℤ) < p := by exact_mod_cast hp.one_lt
  have hq : (jq^(p+1)).coeff k = 0 := by
    apply coeff_jq_pow_of_lt
    rw [hk]
    push_cast
    nlinarith
  have hy : (jqN p^(p+1)).coeff k = 1 := qN_coeff _ _
  have hx : (jq^p * jqN p^p).coeff k = 1 := by rw [hk,q_terms]
  have e := congrArg (fun z : LaurentSeries ℚ => z.coeff k) h
  simp only [coeff_add,coeff_sub,coeff_zero,coeff_sum,hq,hy,hx,zero_add,sub_self] at e
  rw [Finset.sum_eq_single (p,p)] at e
  · rw [← zsmul_eq_mul, coeff_smul, hx] at e
    simpa using e
  · rintro ⟨i,j⟩ ht hne
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp ht
    have hi' : (i:ℤ) ≤ p := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hj' : (j:ℤ) ≤ p := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hij : (i:ℤ) < p ∨ (j:ℤ) < p := by
      by_contra! hn
      exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    have ht' : (jq^i * jqN p^j).coeff k = 0 := by
      apply coeff_eq_zero_of_lt_order
      rw [order_mul (pow_ne_zero i jq_ne_zero) (ne_zero_of_coeff_ne_zero ((qN_coeff p j).trans_ne
        one_ne_zero)),q_ord,qN_ord,hk]
      rcases hij with h'|h' <;> nlinarith
    rw [← zsmul_eq_mul, coeff_smul, ht', smul_zero]
  · simp
end
end StablePlace
