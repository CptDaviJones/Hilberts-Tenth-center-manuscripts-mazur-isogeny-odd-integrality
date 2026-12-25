import MazurOdd.ArcIter
import MazurOdd.Slope
/-! An integral arc on a commutative group scheme over the integers.
For every affine neighbourhood of the identity at p and every coordinate
in this neighbourhood, the primitive of the logarithmic velocity
vanishes on torsion endpoints. The torsion order may be divisible by p. -/
noncomputable section
namespace CuspDisk.Points
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open GoodReductionJacobian.RelativeGroupLaw
variable {G : Scheme.{0}} {g : G ⟶ Spec (CommRingCat.of ℤ)}
  {L : RelativeGroupLaw ℤ g} {hc : L.IsCommutative}
variable {R A B D : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing D]

variable (j : Spec (CommRingCat.of R) ⟶ G) [IsOpenImmersion j]
open CuspDisk.Shrink PowerSeries TrivSqZeroExt
variable {p : ℕ} [Fact p.Prime] {q : ℤ_[p]}
open Filter Topology

theorem point_loop (hq : ‖q‖ < 1) (e : R →+* ℤ_[p]) (he : pt j hc e = 0)
    (x : Pts hc (PS p)) (h0 : move (PowerSeries.constantCoeff (R := ℤ_[p])) x = 0)
    (h1 : move (atQ hq).toRingHom x = 0)
    (v : R →+* DualNumber (PS p)) (hv : pt j hc v = velocity x) (r : R) :
    primitive hq (v r).snd = 0 := by
  have bound (k : ℕ) : rho p ^ k * ‖primitive hq (v r).snd‖ ≤
      ((k+1+(k+1) : ℕ) : ℝ) * rho p ^ (k+1+(k+1)) := by
    obtain ⟨f,hf⟩ := lift_of_map j (PowerSeries.constantCoeff (R := ℤ_[p])) x e
      (h0.trans he.symm)
    obtain ⟨b,hb,h⟩ := iterates_at j e he f (by rwa [hf]) k
    rw [hf] at hb
    obtain ⟨u,hu⟩ := velocity_coord j e he (p^k • x)
    have hm := velocity_multiple j e he x v hv _ u hu r
    have hh := primitive_bound hq _ (by omega : 1 ≤ k+1+(k+1))
      (velocity_error j e he b u (by rw [hb,hu]) (k+1) (Nat.succ_pos k) h r)
    rw [map_sub,primitive_exact_loop j hq e he b (by rw [hb,map_nsmul,h0,smul_zero])
      (by rw [hb,map_nsmul,h1,smul_zero]) r,hm,map_nsmul,zero_sub,norm_neg] at hh
    simpa only [nsmul_eq_mul,Nat.cast_pow,norm_mul,norm_pow,
      rho,PadicInt.norm_def,PadicInt.coe_natCast] using hh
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
  apply (bound k).trans
  push_cast
  rw [show k+1+(k+1) = k+(k+2) by omega, pow_add, pow_add]
  exact le_of_eq (by ring)

theorem point_torsion (hq : ‖q‖ < 1) (e : R →+* ℤ_[p]) (he : pt j hc e = 0)
    (x : Pts hc (PS p)) (h0 : move (PowerSeries.constantCoeff (R := ℤ_[p])) x = 0)
    (h1 : IsOfFinAddOrder (move (atQ hq).toRingHom x))
    (v : R →+* DualNumber (PS p)) (hv : pt j hc v = velocity x) (r : R) :
    primitive hq (v r).snd = 0 := by
  obtain ⟨m,hm,hmx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp h1
  obtain ⟨u,hu⟩ := velocity_coord j e he (m • x)
  have hz := point_loop j hq e he (m • x) (by rw [map_nsmul,h0,smul_zero])
      (by rw [map_nsmul,hmx]) u hu r
  rw [velocity_multiple j e he x v hv _ u hu r,map_nsmul,nsmul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast hm.ne')

end CuspDisk.Points
