import MazurOdd.ArcDiff
import MazurOdd.Primitive

/-!
Vanishing by repeated multiplication by p.

For an augmented Z_p-algebra R write I for the augmentation ideal.
Let P be a ring endomorphism with P(x) = p x mod I² for x in I.
Let a one-form w transform under P by p. A formal arc in Spec R which
takes both 0 and q to the origin has vanishing integral of w from 0 to q.
The proof estimates a first-order error after iteration; it does not
assume a logarithm, a global integral or good reduction of a curve.
-/
namespace CuspDisk.Shrink
noncomputable section
open PowerSeries Filter Topology
open scoped KaehlerDifferential PowerSeries.WithPiTopology
variable {p : ℕ} [hp : Fact p.Prime] {q : ℤ_[p]}
variable {R : Type*} [CommRing R] [Algebra ℤ_[p] R]

structure Multiplication (e : R →ₐ[ℤ_[p]] ℤ_[p]) where
  P : R →ₐ[ℤ_[p]] R
  fixes : ∀ x, e (P x) = e x
  linear : ∀ x ∈ RingHom.ker e, P x - (p : R) * x ∈ (RingHom.ker e)^2

variable {e : R →ₐ[ℤ_[p]] ℤ_[p]}

def Invariant (M : Multiplication e) (w : Ω[R⁄ℤ_[p]]) : Prop :=
  ∀ φ : R →ₐ[ℤ_[p]] PS p, pull (φ.comp M.P) w = p • pull φ w

structure Loop (e : R →ₐ[ℤ_[p]] ℤ_[p]) (hq : ‖q‖ < 1) where
  arc : R →ₐ[ℤ_[p]] PS p
  start : ∀ x, constantCoeff (arc x) = e x
  finish : ∀ x, atQ hq (arc x) = e x

variable {hq : ‖q‖ < 1} {w : Ω[R⁄ℤ_[p]]}

def Loop.advance (L : Loop e hq) (M : Multiplication e) : Loop e hq where
  arc := L.arc.comp M.P
  start x := (L.start _).trans (M.fixes x)
  finish x := (L.finish _).trans (M.fixes x)

theorem iterates (L : Loop e hq) (M : Multiplication e) (hw : Invariant M w) (k : ℕ) :
    ∃ B : Loop e hq, pull B.arc w = (p^k : ℕ) • pull L.arc w ∧
       ∀ x ∈ RingHom.ker e, W (k+1) (B.arc x) := by
  induction k with
  | zero =>
    refine ⟨L,by simp,fun x hx => wt1 ?_⟩
    exact (L.start x).trans (RingHom.mem_ker.mp hx)
  | succ k ih =>
    obtain ⟨B,hB,h⟩ := ih
    refine ⟨B.advance M,?_,?_⟩
    · change pull (B.arc.comp M.P) w = _
      rw [hw B.arc,hB,← mul_smul,pow_succ']
    · intro x hx
      have hh := square_bound B.arc e _ h _ (M.linear x hx)
      rw [map_sub,map_mul,map_natCast] at hh
      change W _ (B.arc (M.P x))
      have ht := ((h x hx).pmul).add (hh.mono (show k+1+1 ≤ k+1+(k+1) by omega))
      rwa [add_sub_cancel] at ht

theorem error_estimate (L : Loop e hq) (M : Multiplication e) (hw : Invariant M w) (k : ℕ) :
    rho p ^ k * ‖primitive hq (pull L.arc w)‖ ≤
      ((k+1+(k+1) : ℕ) : ℝ) * rho p ^ (k+1+(k+1)) := by
  obtain ⟨B,hB,h⟩ := iterates L M hw k
  obtain ⟨x,hx,hjet⟩ := first_jet e w
  have hh := primitive_bound hq _ (by omega : 1 ≤ k+1+(k+1)) (pull_error B.arc e _ h _ hjet)
  have he := RingHom.mem_ker.mp hx
  rw [map_sub,pull_D,hB,map_sub,map_nsmul,primitive_euler hq _
    ((B.start _).trans he), B.finish, he] at hh
  simpa only [PadicInt.coe_zero,sub_zero,nsmul_eq_mul,Nat.cast_pow,norm_mul,norm_pow,
    rho,PadicInt.norm_def,PadicInt.coe_natCast] using hh

theorem integral_zero (L : Loop e hq) (M : Multiplication e) (hw : Invariant M w) :
    primitive hq (pull L.arc w) = 0 := by
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one 1 (rho_pos p).le (rho_lt p)
  simp only [pow_one] at ht
  have hz : Tendsto (fun k : ℕ => (2 : ℝ) * (k * rho p ^ k + rho p ^ k) * rho p ^ 2)
      atTop (𝓝 0) := by
    simpa using ((ht.add (tendsto_pow_atTop_nhds_zero_of_lt_one
      (rho_pos p).le (rho_lt p))).const_mul (2 : ℝ)).mul_const (rho p ^ 2)
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply ge_of_tendsto' hz
  intro k
  apply le_of_mul_le_mul_left _ (pow_pos (rho_pos p) k)
  apply (error_estimate L M hw k).trans
  push_cast
  rw [show k+1+(k+1) = k+(k+2) by omega, pow_add, pow_add]
  exact le_of_eq (by ring)
end
end CuspDisk.Shrink
