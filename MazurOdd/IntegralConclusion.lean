import MazurOdd.StalkAJ
/-! Genuine regularity on the integral two-chart curve, followed by
the unconditional frozen assertion via the previously checked criterion. -/
noncomputable section
namespace CuspDisk.Generic.Fibre
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open NeronModelInfra GoodReductionJacobian ModularCurve AlgebraicGeometry.RelPicard
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve IsLocalRing CuspDisk.Infinity CuspDisk.Neron
open StablePlace MazurDescent CuspDisk.Points CuspDisk.Shrink
open scoped Classical
variable {N p : ℕ} [Fact N.Prime] [Fact p.Prime]
open P2MW.S_ModularCurve_exists_dRModelPackage_ffPin
open AlgebraicCurve.TwoChartIntegralModel
set_option maxHeartbeats 550000


theorem stalk_fraction (r : Stalk N p) :
    ∃ a b : InfRing N, IsUnit (PowerSeries.constantCoeff (disk N p b)) ∧
      toField N p r * generic N b = generic N a := by
  obtain ⟨⟨a,s⟩,h⟩ := IsLocalization.surj (cuspPrime N p).primeCompl r
  refine ⟨a,s.val,denom_unit s,?_⟩
  let i := algebraMap (InfRing N) (Stalk N p)
  change r * i s.val = i a at h
  have he (c : InfRing N) : toField N p (i c) = generic N c := DFunLike.congr_fun field_comp c
  rw [← he,← he,← map_mul,h]

theorem stalk_regular (d : TestData N p)
    (y : Pts d.A.J.comm (Stalk N p)) (h : move (toField N p) y = genAJ d.A) :
    ∀ r : d.C.R, ∃ a b : InfRing N, IsUnit (PowerSeries.constantCoeff (disk N p b)) ∧
      (d.f r : M N) * generic N b = generic N a := by
  obtain ⟨g,hg⟩ := lift_of_map d.C.j (toOrigin N p) y d.C.e
    ((stalk_zero d.A y h).trans d.C.unit.symm)
  rw [← hg,← d.start,move_pt] at h
  have he := Points.inj d.C.j h
  intro r
  have hh : toField N p (g r) = (d.f r : M N) := DFunLike.congr_fun he r
  rw [← hh]
  exact stalk_fraction (g r)

theorem regular_at_origin (N p : ℕ) [Fact N.Prime] [Fact p.Prime] (hn : N = 11 ∨ 17 ≤ N) :
    ∃ d : TestData N p, RegularAtOrigin d := by
  obtain ⟨A,y,hy⟩ := stalk_extension N p hn
  obtain ⟨C⟩ := Points.chart_exists A.J.comm p
  obtain ⟨f,he,h0⟩ := chart_values _ (pinned A) C
  obtain ⟨B,hB⟩ := finite_generators C
  let d : TestData N p := ⟨A,C,f,B,he,h0,hB⟩
  exact ⟨d,fun r _ => stalk_regular d y hy r⟩

theorem bad_reduction_regular (N : ℕ) [Fact N.Prime] (hn : N = 11 ∨ 17 ≤ N) :
    ∃ d : TestData N N, RegularAtOrigin d :=
  regular_at_origin N N hn

theorem mazur_isogeny_odd_integrality : MazurDescent.Frozen :=
  from_local_regular fun N p _ _ hn _ => regular_at_origin N p hn


end CuspDisk.Generic.Fibre
