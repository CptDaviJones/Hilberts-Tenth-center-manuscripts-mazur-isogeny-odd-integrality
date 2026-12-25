import MazurOdd.IntegralConclusion
/-! The three formulations of the local extension problem hold on the same
data.  The last theorem writes out the Goldbach target without any abbreviation. -/
namespace CuspDisk.Generic.Fibre

/-- The choice of Abel--Jacobi model can precede the choice of prime.
    Every admissible set of local coordinates on it works. -/
theorem uniform_extension (N : ℕ) [Fact N.Prime] (hn : N = 11 ∨ 17 ≤ N) :
    ∃ A : AJModel N, ∀ (p : ℕ) [Fact p.Prime],
      (∃ d : TestData N p, d.A = A) ∧
      (∀ d : TestData N p, d.A = A →
        RegularAtOrigin d ∧ Clean d ∧ Extends p (genAJ d.A)) := by
  obtain ⟨A,hA⟩ := uniform_stalk N hn
  refine ⟨A,?_⟩
  intro p _
  constructor
  · obtain ⟨C⟩ := CuspDisk.Points.chart_exists A.J.comm p
    obtain ⟨f,he,h0⟩ := chart_values _ (pinned A) C
    obtain ⟨B,hB⟩ := finite_generators C
    exact ⟨⟨A,C,f,B,he,h0,hB⟩,rfl⟩
  · intro d hd
    have hu := hA p
    rw [← hd] at hu
    obtain ⟨y,hy⟩ := hu
    have hr : RegularAtOrigin d := fun r _ => stalk_regular d y hy r
    have hc := clean_of_regular d hr
    exact ⟨hr,hc,(clean_iff_extends d).mp hc⟩

theorem integral_extension (N p : ℕ) [Fact N.Prime] [Fact p.Prime] (hn : N = 11 ∨ 17 ≤ N) :
    ∃ d : TestData N p, RegularAtOrigin d ∧ Clean d ∧ Extends p (genAJ d.A) := by
  obtain ⟨d,h⟩ := regular_at_origin N p hn
  have hc := clean_of_regular d h
  exact ⟨d,h,hc,(clean_iff_extends d).mp hc⟩

theorem bad_reduction_extension (N : ℕ) [Fact N.Prime] (hn : N = 11 ∨ 17 ≤ N) :
    ∃ d : TestData N N, RegularAtOrigin d ∧ Clean d ∧ Extends N (genAJ d.A) :=
  integral_extension N N hn

end CuspDisk.Generic.Fibre

open scoped Classical

theorem mazur_isogeny_odd_integrality :
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], let L := AlgebraicClosure ℚ;
    ∀ Q : (E.toAffine.baseChange L).Point, (addOrderOf Q).Prime →
      (addOrderOf Q = 11 ∨ 17 ≤ addOrderOf Q) →
      (∀ σ : L ≃ₐ[ℚ] L, ∃ k : ℕ,
        WeierstrassCurve.Affine.Point.map (W' := E.toAffine) σ.toAlgHom Q = k • Q) →
      ∀ p : ℕ, p.Prime → 2 < p → ¬ p ∣ E.j.den :=
  CuspDisk.Generic.Fibre.mazur_isogeny_odd_integrality
