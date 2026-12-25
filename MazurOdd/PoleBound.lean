/-
The existence step adapts TianyiPeng/fermats-last-theorem,
commit 9e5f05a13048588eeef806e16f4cb2161801bc8a,
P2M/Sol/S_ValuationSubring_exists_liesOverPrime_algebraicClosure_rat.lean.
Copyright 2026 Anthropic, PBC. Licensed under Apache-2.0.
The adaptation uses a direct Nat.Prime argument and a shorter nonunit proof.
The denominator estimate and final combination are new.
-/
import Definitions.Def_FLTPrelim_Ramification
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Coprime.Lemmas


namespace PoleBound

theorem exists_over {p : ℕ} (hp : p.Prime) :
    ∃ A : ValuationSubring (AlgebraicClosure ℚ), A.LiesOverPrime p := by
  let R : Subring (AlgebraicClosure ℚ) := ⊥
  have hn : ¬ IsUnit (p : R) := by
    rw [isUnit_iff_exists_inv]
    rintro ⟨z,hz⟩
    have e : (p : AlgebraicClosure ℚ) * (z : AlgebraicClosure ℚ) = 1 := by
      simpa using congrArg R.subtype hz
    obtain ⟨n,hn⟩ := Subring.mem_bot.mp z.2
    rw [← hn] at e
    have h : (p : ℤ) * n = 1 := by exact_mod_cast e
    have hle := Int.le_of_dvd (by decide : (0:ℤ) < 1) (show (p:ℤ) ∣ 1 from ⟨n,h.symm⟩)
    have htwo := hp.two_le
    omega
  obtain ⟨A,_,hA⟩ := Ideal.image_subset_nonunits_valuationSubring
    (Ideal.span {(p : R)}) (fun h => hn (Ideal.span_singleton_eq_top.mp h))
  exact ⟨A, hA ⟨(p:R), Ideal.subset_span rfl, by simp⟩⟩

theorem gt_one_of_dvd_den {p : ℕ} {x : ℚ} (hd : p ∣ x.den)
    {A : ValuationSubring (AlgebraicClosure ℚ)} (hA : A.LiesOverPrime p) :
    1 < A.valuation (algebraMap ℚ (AlgebraicClosure ℚ) x) := by
  have small : A.valuation (p : AlgebraicClosure ℚ) < 1 :=
    A.mem_nonunits_iff.mp hA
  have den : A.valuation (x.den : AlgebraicClosure ℚ) < 1 := by
    obtain ⟨m,hm⟩ := hd
    rw [hm, Nat.cast_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le
      ((A.valuation_le_one_iff _).mpr (natCast_mem A m))) small
  by_contra! h
  have eq : algebraMap ℚ (AlgebraicClosure ℚ) x * (x.den : AlgebraicClosure ℚ)
      = (x.num : AlgebraicClosure ℚ) := by
    have e : x * (x.den : ℚ) = x.num := (div_eq_iff (by exact_mod_cast x.den_ne_zero)).mp
      x.num_div_den |>.symm
    simpa only [map_mul, map_natCast, map_intCast] using congrArg (algebraMap ℚ (AlgebraicClosure ℚ)) e
  have num : A.valuation (x.num : AlgebraicClosure ℚ) < 1 := by
    rw [← eq, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le h) den
  obtain ⟨a,b,ab⟩ := x.isCoprime_num_den
  have bez : (a : AlgebraicClosure ℚ) * x.num + (b : AlgebraicClosure ℚ) * x.den = 1 := by
    exact_mod_cast ab
  have bad : A.valuation (1 : AlgebraicClosure ℚ) < 1 := by
    rw [← bez]
    apply A.valuation.map_add_lt
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le
        ((A.valuation_le_one_iff _).mpr (intCast_mem A a))) num
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le
        ((A.valuation_le_one_iff _).mpr (intCast_mem A b))) den
  simp at bad

theorem exists_gt_one {x : ℚ} {p : ℕ} (hp : p.Prime) (hd : p ∣ x.den) :
    ∃ A : ValuationSubring (AlgebraicClosure ℚ), A.LiesOverPrime p ∧
      1 < A.valuation (algebraMap ℚ (AlgebraicClosure ℚ) x) := by
  obtain ⟨A,hA⟩ := exists_over hp
  exact ⟨A,hA,gt_one_of_dvd_den hd hA⟩

end PoleBound
