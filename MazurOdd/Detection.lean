import Definitions.Def_ModularCurve_HeckeModule

import MazurOdd.CuspPair

namespace FLTAudit.Uniform
open ModularCurve AlgebraicCurve
noncomputable section

/-- For each nonzero operator t, one may choose a different differential.
Only its logarithm on the orbit of D and its positive coefficients matter.
First orient the cusp to infinity. -/
structure Expansion {J : Type} [AddCommGroup J] [Module HeckeAlg J]
    (N ℓ : ℕ) [Fact ℓ.Prime] (D : J) (t : HeckeAlg) where
  z : ℚ_[ℓ]
  small : ‖z‖ < 1
  nonzero : z ≠ 0
  U : Submodule HeckeAlg J
  mem : D ∈ U
  log : U →+ ℚ_[ℓ]
  coeff : HeckeAlg → ℕ → ℚ_[ℓ]
  bounded : ∃ B : ℝ, ∀ n : ℕ, 0 < n → ‖coeff t n‖ ≤ B
  detects : ∃ n : ℕ, 0 < n ∧ coeff t n ≠ 0
  step : ∀ (s : HeckeAlg) (r : Nat.Primes),
    coeff (heckeGen r * s) = CuspLog.primeStep N r.val (coeff s)
  integral : ∀ s : HeckeAlg, HasSum
    (fun n : ℕ => coeff s n * z^n / (n : ℚ_[ℓ])) (log (s • (⟨D,mem⟩ : U)))

theorem no_torsion {J : Type} [AddCommGroup J] [Module HeckeAlg J]
    {N ℓ : ℕ} [Fact ℓ.Prime] (hℓ : 2 < ℓ) {D : J} {t : HeckeAlg}
    (c : Expansion N ℓ D t) : ¬ IsOfFinAddOrder (t • D) := by
  let x : c.U := ⟨D,c.mem⟩
  let op (r : Nat.Primes) : c.U →+ c.U := DistribSMul.toAddMonoidHom c.U (heckeGen r)
  let rel (y : c.U) (b : ℕ → ℚ_[ℓ]) := ∃ s : HeckeAlg, y = s • x ∧ b = c.coeff s
  intro ht
  apply CuspLog.nontorsion_of_pair N (D := t • x) op c.log rel hℓ c.small c.nonzero
    c.bounded c.detects ⟨t,rfl,rfl⟩
  · rintro _ _ r ⟨s,rfl,rfl⟩
    exact ⟨heckeGen r * s, (mul_smul _ _ _).symm, (c.step s r).symm⟩
  · rintro _ _ ⟨s,rfl,rfl⟩
    exact c.integral s
  · obtain ⟨n,hn,hzero⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,hn,Subtype.ext hzero⟩

end
end FLTAudit.Uniform
