import MazurOdd.ArcComparison
import MazurOdd.FLTEntry
import Theorems.Thm_ModularCurve_ker_heckeEvalForms_latticeRestrict_eq_ker_heckeEvalBar

/-! Conditional end-to-end theorem. No asserted existence of the comparison. -/
noncomputable section
namespace CuspDisk.Neron
open ModularCurve AlgebraicCurve MazurDescent StablePlace
open WeierstrassCurve Affine
open scoped Classical

variable {N p : ℕ} [Fact N.Prime] [Fact p.Prime]

theorem obstruction_native (hn : N = 11 ∨ 17 ≤ N) (ho : 2 < p)
    (P : Pole N p) (z : Parameter P) :
    ∃ A U f g, Obstruction P z A U f g := by
  let hc := heckeOperatorsCommuteBar N
  obtain ⟨_,t,_,ht,_,hfin⟩ := arithmetic_descent N hn _ (P.fixed_D (deg_cuspInftyBar N))
  exact test_of_torsion hc ho P z t hfin (detects_of_ker hc
    (ker_heckeEvalForms_latticeRestrict_eq_ker_heckeEvalBar N hc) t ht)

theorem no_pole (hn : N = 11 ∨ 17 ≤ N) (ho : 2 < p)
    (P : Pole N p) (z : Parameter P) (h : Realised z) : False := by
  obtain ⟨M,K,_,_,a,cmp⟩ := h
  let hc := heckeOperatorsCommuteBar N
  obtain ⟨_,t,_,ht,_,hfin⟩ := arithmetic_descent N hn _ (P.fixed_D (deg_cuspInftyBar N))
  exact exclude a cmp ho t hfin (detects_of_ker hc
    (ker_heckeEvalForms_latticeRestrict_eq_ker_heckeEvalBar N hc) t ht)

def Geometry : Prop :=
  ∀ (N p : ℕ) [Fact N.Prime] [Fact p.Prime], N = 11 ∨ 17 ≤ N → 2 < p →
    ∀ (P : Pole N p) (z : Parameter P), Realised z

theorem conditional_frozen (geo : Geometry) : Frozen := by
  intro E hE K Q hp hn hs p hl ho hd
  let : Fact (addOrderOf Q).Prime := ⟨hp⟩
  let : Fact p.Prime := ⟨hl⟩
  obtain ⟨P,_,⟨z⟩⟩ := point_native hp (by omega) E Q rfl hs hd
  exact no_pole hn ho P z (geo _ _ hn ho P z)

end CuspDisk.Neron
