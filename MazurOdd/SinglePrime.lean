import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Single-prime consequence of quotient specialization

The mathematical interfaces in this abstract proof follow
TianyiPeng/fermats-last-theorem, 9e5f05a13048588eeef806e16f4cb2161801bc8a,
Definitions/Def_ModularCurve_MazurStepThreeInputs.lean, lines 28–37 and 55–78.
The upstream work is copyright 2026 Anthropic, PBC under Apache-2.0.

Here ℓ is the residue prime. We work directly with the finite set of rational
images, using only the nonnegative multiples of one fixed divisor class.
No construction of a modular curve, a finite quotient, or a specialization
map is asserted. Equality in the quotient does not by itself identify points.
-/

namespace SinglePrime

variable {J A T I : Type*} [AddCommGroup J] [AddCommGroup A] [AddCommGroup T]

/-- Every multiple of a fixed divisor class maps into the rational set
when the latter is presented as an image of classes fixed modulo K. -/
theorem all_multiples (π : J →+ A) (act : I → J →+ J) (K : AddSubgroup J)
    (y : J) (fixed : ∀ i, act i y = y) (n : ℕ) :
    n • π y ∈ π '' {x : J | ∀ i, act i x - x ∈ K} := by
  refine ⟨n • y, ?_, map_nsmul π n y⟩
  intro i
  rw [map_nsmul, fixed, sub_self]
  exact K.zero_mem

/-- A finite set containing the orbit under multiplication by natural
numbers suffices. It need not be packaged as a finite subgroup. -/
theorem torsion {S : Set A} (fin : S.Finite) (z : A) (hz : ∀ n : ℕ, n • z ∈ S) :
    ∃ n : ℕ, 0 < n ∧ n • z = 0 := by
  obtain ⟨a,b,lt,e⟩ := fin.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => n • z) hz
  refine ⟨b-a, Nat.sub_pos_of_lt lt, ?_⟩
  apply add_right_cancel (b := a • z)
  rw [← add_smul, Nat.sub_add_cancel lt.le, zero_add]
  exact e.symm

/-- Combine prime-to-ℓ and ℓ-primary injectivity for a single ℓ. -/
theorem zero_at_odd_prime (ℓ : ℕ) (hl : ℓ.Prime) (ho : ℓ ≠ 2)
    {S : Set A} (fin : S.Finite) (s : A →+ T)
    (primeTo : ∀ z ∈ S, (∃ m : ℕ, ¬ ℓ ∣ m ∧ m • z = 0) → s z = 0 → z = 0)
    (primary : ℓ ≠ 2 → ∀ z ∈ S, (∃ k : ℕ, ℓ ^ k • z = 0) → s z = 0 → z = 0)
    (z : A) (hz : ∀ n : ℕ, n • z ∈ S) (sp : s z = 0) : z = 0 := by
  obtain ⟨n,hn,kill⟩ := torsion fin z hz
  obtain ⟨k,m,hm,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' ℓ hl.ne_one
  refine primary ho z (by simpa using hz 1) ⟨k, ?_⟩ sp
  apply primeTo _ (hz (ℓ^k)) ⟨m,hm,?_⟩
  · rw [map_nsmul, sp, smul_zero]
  · rw [← mul_smul, Nat.mul_comm, ← he, kill]

end SinglePrime
