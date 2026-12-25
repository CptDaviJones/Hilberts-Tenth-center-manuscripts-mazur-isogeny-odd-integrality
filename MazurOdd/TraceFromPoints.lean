import MazurOdd.PointTrace
import MazurOdd.ZeroLift
/-! Final comparison with no differential hypotheses. At the generic
point we ask only for the ordinary Hecke sum of geometric points,
allowed to differ by any constant point. -/
noncomputable section
namespace CuspDisk.Generic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open ModularCurve AlgebraicCurve StablePlace CuspDisk.Infinity CuspDisk.Shrink
open CuspDisk.Points CuspDisk.Neron PowerSeries TrivSqZeroExt
open scoped KaehlerDifferential Classical
variable {N p : ℕ} [Fact N.Prime] [Fact p.Prime] {K : Type} [Field K]
variable {J : JZeroNeronIdentityComponent N}

open MazurDescent

def Orbital (y : Y J) (r : Nat.Primes) (T : Operator J (heckeGen r)) : Prop :=
  letI : NeZero r.val := ⟨r.2.ne_zero⟩
  ∃ (S : Finset (M (N * r.val) →ₐ[L] Closure N)) (c : Pts J.comm L),
    (∀ σ, σ ∈ S ↔ σ.comp (heckeBetaBar L N r.val) = inclusion N) ∧
    move (inclusion N).toRingHom (T.action y) =
      (∑ σ ∈ S, move (σ.comp (heckeAlphaBar L N r.val)).toRingHom y) +
      move (algebraMap L (Closure N)) c

def PointSums (y : Y J) : Prop :=
  ∀ r : Nat.Primes, ∃ T : Operator J (heckeGen r), Orbital y r T

theorem traces_of_points (p : ℕ) [Fact p.Prime] (y : Y J) (hy : PointSums y) :
    Traces p y := by
  intro r
  let : Fact r.val.Prime := ⟨r.2⟩
  let : NeZero r.val := ⟨r.2.ne_zero⟩
  obtain ⟨T,S,c,hS,h⟩ := hy r
  refine ⟨T,fun s => ?_⟩
  rw [heckeDiffBar_eq]
  exact derivative_trace (heckeAlphaBar L N r.val) (heckeBetaBar L N r.val)
    (finiteAlong_heckeBetaBar_of_prime L N r.val) S hS y _ c h s

def AlgebraicInput (N p : ℕ) [Fact N.Prime] [Fact p.Prime] : Prop :=
  ∃ (J : JZeroNeronIdentityComponent N) (d : Neighbourhood J p),
    hasZero d ∧ ∀ y, GenericAt d y → PointSums y

theorem prime_input (h : AlgebraicInput N p) : PrimeInput N p := by
  obtain ⟨J,d,hz,hg⟩ := h
  exact ⟨J,d,hz,fun y hy => traces_of_points p y (hg y hy)⟩

theorem from_points
    (geo : ∀ (N p : ℕ) [Fact N.Prime] [Fact p.Prime],
      N = 11 ∨ 17 ≤ N → 2 < p → AlgebraicInput N p) : Frozen :=
  prime_conditional fun N p _ _ hn ho => prime_input (geo N p hn ho)

end CuspDisk.Generic
