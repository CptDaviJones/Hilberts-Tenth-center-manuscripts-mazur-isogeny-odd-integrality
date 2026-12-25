import MazurOdd.CuspPrime
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
Test on the coefficient side of a fixed Hecke translate.
The ring and its generators are definitionally FLT's ModularCurve.HeckeAlg
and heckeGen (Definitions/Def_HeckeGalois_EichlerShimura.lean, lines 14-16).
F is intended to be the integral lattice of weight two cusp forms.
This checks the reduction, without asserting a geometric vanishing theorem.
-/

namespace FLTAudit.CuspLog
noncomputable section

variable {F : Type*} [AddCommGroup F] [Module (MvPolynomial Nat.Primes ℤ) F]
variable {N p : ℕ} [Fact p.Prime] {z : ℚ_[p]}

def coefficientAt (p : ℕ) [Fact p.Prime] (a : F → ℕ → ℤ) (f : F) (n : ℕ) : ℚ_[p] :=
  (a f n : ℚ_[p])

/-- The good-prime T and bad-prime U recurrences on one integral lattice. -/
def IntegralStep (N : ℕ) (a : F → ℕ → ℤ) : Prop :=
  ∀ (f : F) (r : Nat.Primes) (n : ℕ),
    a ((MvPolynomial.X r : MvPolynomial Nat.Primes ℤ) • f) n =
      a f (r.val * n) +
      if r.val ∣ n ∧ r.val ≠ N then (r.val : ℤ) * a f (n / r.val) else 0

theorem word_on_fixed_translate
    (a : F → ℕ → ℤ) (hstep : IntegralStep N a)
    (t : MvPolynomial Nat.Primes ℤ) (w : List Nat.Primes) (f : F) :
    ∃ g : F, primeWord N w (coefficientAt p a (t • f)) = coefficientAt p a (t • g) := by
  induction w generalizing f with
  | nil => exact ⟨f, rfl⟩
  | cons r rs ih =>
    let Xr : MvPolynomial Nat.Primes ℤ := MvPolynomial.X r
    have e : primeStep N r.val (coefficientAt p a (t • f)) =
        coefficientAt p a (t • (Xr • f)) := by
      rw [smul_comm t Xr f]
      funext n
      simp only [coefficientAt, Xr, hstep (t • f) r n, primeStep]
      split <;> push_cast <;> rfl
    change ∃ g : F, primeWord N rs (primeStep N r.val (coefficientAt p a (t • f))) = _
    rw [e]
    exact ih (Xr • f)

theorem one_nonzero_primitive
    (a : F → ℕ → ℤ) (hstep : IntegralStep N a)
    (t : MvPolynomial Nat.Primes ℤ) (hp : 2 < p)
    (hz : ‖z‖ < 1) (hz0 : z ≠ 0)
    (hne : ∃ f : F, ∃ n : ℕ, 0 < n ∧ a (t • f) n ≠ 0) :
    ∃ g : F, (∑' n : ℕ, (a (t • g) n : ℚ_[p]) * z^n / (n : ℚ_[p])) ≠ 0 := by
  obtain ⟨f,n,hn,hf⟩ := hne
  have hb : ∃ B : ℝ, ∀ k : ℕ, 0 < k → ‖coefficientAt p a (t • f) k‖ ≤ B :=
    ⟨1, fun k _ => Padic.norm_int_le_one _⟩
  have hx : coefficientAt p a (t • f) n ≠ 0 := by
    unfold coefficientAt
    exact_mod_cast hf
  obtain ⟨w, hw⟩ := exists_primeWord_tsum_ne_zero N hp hz hz0 hb ⟨n,hn,hx⟩
  obtain ⟨g, hg⟩ := word_on_fixed_translate (p := p) a hstep t w f
  rw [hg] at hw
  exact ⟨g,hw⟩

/-- Only need vanishing of the primitives for this fixed operator under the
given torsion relation. No map from the whole Hecke orbit is requested. -/
theorem exclude_by_primitive
    {J : Type*} [AddCommGroup J] [Module (MvPolynomial Nat.Primes ℤ) J]
    (D : J) (a : F → ℕ → ℤ) (hstep : IntegralStep N a)
    (t : MvPolynomial Nat.Primes ℤ) (hp : 2 < p)
    (hz : ‖z‖ < 1) (hz0 : z ≠ 0)
    (hne : ∃ f : F, ∃ n : ℕ, 0 < n ∧ a (t • f) n ≠ 0)
    (m : ℕ) (hm : 0 < m) (ht : m • (t • D) = 0)
    (hvan : ∀ k : ℕ, 0 < k → k • (t • D) = 0 → ∀ g : F,
      (∑' n : ℕ, (a (t • g) n : ℚ_[p]) * z^n / (n : ℚ_[p])) = 0) : False := by
  obtain ⟨g,hg⟩ := one_nonzero_primitive a hstep t hp hz hz0 hne
  exact hg (hvan m hm ht g)

end
end FLTAudit.CuspLog
