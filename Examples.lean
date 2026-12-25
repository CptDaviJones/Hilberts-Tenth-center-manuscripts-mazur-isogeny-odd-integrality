import MazurOdd

/-! A direct reconstruction of the argument, followed by four applications
of the public theorem. All use only the library imported above. -/
example : MazurDescent.Frozen := mazur_isogeny_odd_integrality

noncomputable section
namespace CuspDisk.Generic.Fibre
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open NeronModelInfra GoodReductionJacobian ModularCurve AlgebraicGeometry.RelPicard
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve IsLocalRing CuspDisk.Infinity CuspDisk.Neron
open StablePlace MazurDescent CuspDisk.Points CuspDisk.Shrink
open scoped Classical
variable {N p : ℕ} [Fact N.Prime] [Fact p.Prime]

/-- Feed the actual parameter through the same pinned generic point, its
integral arc, the Hecke traces and the second cusp. Works also at p = N. -/
theorem exclude_parameter (hn : N = 11 ∨ 17 ≤ N) (ho : 2 < p)
    (P : Pole N p) (z : Parameter P) : False := by
  obtain ⟨A,hA⟩ := uniform_extension N hn
  obtain ⟨⟨d,hd⟩,hd'⟩ := hA p
  have he := (hd' d hd).2.2
  have hp := pinned d.A
  obtain ⟨_,a,ha,h⟩ := arc_of_extension (AlgebraicClosure ℚ_[p]) z (genAJ d.A) hp he
  exact two_cusps hn ho a ha _ h (hp.traces p) hp.zero

theorem via_actual_kernel : Frozen := by
  intro E hE K Q hp hn hs p hl ho hd
  let : Fact (addOrderOf Q).Prime := ⟨hp⟩
  let : Fact p.Prime := ⟨hl⟩
  obtain ⟨P,_,⟨z⟩⟩ := point_native hp (by omega) E Q rfl hs hd
  exact exclude_parameter hn ho P z

end CuspDisk.Generic.Fibre
end

namespace MazurApplication
open WeierstrassCurve Affine
open scoped Classical

/-- Apply the exact odd-integrality result to rational points at an arbitrary
odd prime. Specialize to 5 below. -/
theorem rational_odd (E : WeierstrassCurve ℚ) [E.IsElliptic] (P : E.toAffine.Point)
    (hp : (addOrderOf P).Prime) (hb : addOrderOf P = 11 ∨ 17 ≤ addOrderOf P)
    (p : ℕ) (h : p.Prime) (ho : 2 < p) : ¬ p ∣ E.j.den := by
  let L := AlgebraicClosure ℚ
  let i := Algebra.ofId ℚ L
  let Q : (E.toAffine.baseChange L).Point := Point.map (W' := E.toAffine) i P
  have he : addOrderOf Q = addOrderOf P :=
    addOrderOf_injective (Point.map (W' := E.toAffine) i) (Point.map_injective i) P
  apply Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality E Q (he.symm ▸ hp)
    (by rw [he]; exact hb) _ p h ho
  intro σ
  refine ⟨1, ?_⟩
  rw [one_smul]
  exact Point.map_baseChange (W' := E.toAffine) σ.toAlgHom P

theorem five_integral : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    ∀ P : E.toAffine.Point, (addOrderOf P).Prime → 17 ≤ addOrderOf P → ¬ 5 ∣ E.j.den :=
  fun E _ P hp hb => rational_odd E P hp (Or.inr hb) 5 (by decide) (by decide)

end MazurApplication


namespace MazurApplication
open WeierstrassCurve Affine
open scoped Classical

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]
variable (Q : (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point)
variable (hp : (addOrderOf Q).Prime)
variable (hn : addOrderOf Q = 11 ∨ 17 ≤ addOrderOf Q)
variable (hs : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, ∃ k : ℕ,
    Point.map (W' := E.toAffine) σ.toAlgHom Q = k • Q)

include hp hn hs in
theorem level_not_dvd_den : ¬ addOrderOf Q ∣ E.j.den :=
  Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality E Q hp hn hs
    (addOrderOf Q) hp (by omega)

include hp hn hs in
theorem j_den_power_of_two : ∃ k : ℕ, E.j.den = 2 ^ k := by
  refine ⟨E.j.den.primeFactorsList.length,
    Nat.eq_prime_pow_of_unique_prime_dvd E.j.den_nz ?_⟩
  intro p hprime hdvd
  by_contra hne
  have hmin := hprime.two_le
  exact Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality E Q hp hn hs
    p hprime (by omega) hdvd

end MazurApplication

#print axioms Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality
#print axioms CuspDisk.Generic.Fibre.bad_reduction_extension
#print axioms CuspDisk.Generic.Fibre.via_actual_kernel
#print axioms MazurApplication.rational_odd
#print axioms MazurApplication.five_integral
#print axioms MazurApplication.level_not_dvd_den
#print axioms MazurApplication.j_den_power_of_two
