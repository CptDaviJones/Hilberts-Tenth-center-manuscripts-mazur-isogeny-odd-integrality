import MazurOdd.MazurIsogenyOddIntegrality

/-- Odd integrality for a Galois-stable cyclic subgroup of prime order
    N = 11 or N ≥ 17. The chosen generator need not be rational. -/
theorem Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality : (by
  classical
  exact ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], let L := AlgebraicClosure ℚ; ∀ Q : (E.toAffine.baseChange L).Point, (addOrderOf Q).Prime → (addOrderOf Q = 11 ∨ 17 ≤ addOrderOf Q) → (∀ σ : L ≃ₐ[ℚ] L, ∃ k : ℕ, WeierstrassCurve.Affine.Point.map (W' := E.toAffine) σ.toAlgHom Q = k • Q) → ∀ p : ℕ, p.Prime → 2 < p → ¬ p ∣ E.j.den) := by
  exact mazur_isogeny_odd_integrality
