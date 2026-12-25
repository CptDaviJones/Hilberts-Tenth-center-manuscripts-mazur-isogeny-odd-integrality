import MazurOdd.HeckeDual
import MazurOdd.Vanishing
import MazurOdd.DiskPoint
import MazurOdd.ActualPole
import Theorems.Thm_ModularCurve_mem_regularDifferentialsBar_of_coeffMap_diffQExpBar_eq_qExpansion
import Theorems.Thm_ModularCurve_deg_cuspInftyBar

/-! A common test over the genuine FLT points and differentials. -/
namespace CuspDisk
noncomputable section
open FLTAudit.CuspLog ModularCurve AlgebraicCurve MazurDescent StablePlace CuspDisk.Shrink
open WeierstrassCurve Affine
open scoped KaehlerDifferential Classical
variable {N p : ℕ} [NeZero N] [Fact p.Prime]

theorem regular (f : Lat N) : omega N f ∈ regularDifferentialsBar N :=
  mem_regularDifferentialsBar_of_coeffMap_diffQExpBar_eq_qExpansion N emb f.val _ (represents f)

theorem aZ_nsmul (m : ℕ) (f : Lat N) (n : ℕ) : aZ (m • f) n = m * aZ f n := by
  apply Int.cast_injective (α := Qbar)
  rw [Int.cast_mul,Int.cast_natCast,← omega_coeff, map_nsmul, map_nsmul,
    HahnSeries.coeff_smul, omega_coeff, nsmul_eq_mul]

theorem kill_and_detect (hc : HeckeOperatorsCommuteBar N)
    (D : JZero N) (t : HeckeAlg)
    (hfin : IsOfFinAddOrder (heckeEvalBar hc t D))
    (h : ∃ f : Lat N, ∃ n : ℕ, 0 < n ∧ aZ (t • f) n ≠ 0) :
    ∃ s : HeckeAlg, heckeEvalBar hc s D = 0 ∧
      ∃ f : Lat N, ∃ n : ℕ, 0 < n ∧ aZ (s • f) n ≠ 0 := by
  obtain ⟨m,hm,hmt⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
  obtain ⟨f,n,hn,hf⟩ := h
  refine ⟨m • t,?_,f,n,hn,?_⟩
  · rw [map_nsmul,LinearMap.smul_apply,hmt]
  · rw [smul_assoc,aZ_nsmul]
    exact mul_ne_zero (by exact_mod_cast hm.ne') hf

theorem point_native (hn : N.Prime) (h2 : N ≠ 2)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (Q : (E.toAffine.baseChange L).Point)
    (ho : addOrderOf Q = N)
    (hs : ∀ σ : L ≃ₐ[ℚ] L, ∃ k : ℕ, Point.map (W' := E.toAffine) σ.toAlgHom Q = k • Q)
    (hd : p ∣ E.j.den) :
    ∃ P : Pole N p, Matches P E Q ∧ Nonempty (Parameter P) :=
  actual_parameter ⟨smooth_velu_native,root_velu_native,symmetric_data_native,
    lift_root_native,unique_lift_native⟩ hn h2 E Q ho hs hd

def series (p : ℕ) [Fact p.Prime] (f : Lat N) : PS p :=
  PowerSeries.mk fun n => (aZ f n : ℤ_[p])

omit [NeZero N] in
theorem scaled_eval {x : ℤ_[p]} (hx : ‖x‖ < 1) (c : ℤ_[p]) (f : Lat N) :
    primitive hx (PowerSeries.C c * series p f) =
    (c : ℚ_[p]) * (∑' n : ℕ, (aZ f n : ℚ_[p]) * (x : ℚ_[p])^n / (n : ℚ_[p])) := by
  rw [primitive_eq,← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [PowerSeries.coeff_C_mul,series,PowerSeries.coeff_mk,PadicInt.coe_mul,PadicInt.coe_intCast]
  ring

/-- All conclusions here follow from the putative input and an ordinary arithmetic
descent. A differential on the curve and a matching correspondence on J are fixed. -/
def Obstruction (P : Pole N p) (q : Parameter P) (A : EndJ N) (U : EndΩ N)
    (f g : Lat N) : Prop :=
  Paired N A U ∧ A (P.D (deg_cuspInftyBar N)) = 0 ∧
  U (omega N f) = omega N g ∧
  omega N f ∈ regularDifferentialsBar N ∧ omega N g ∈ regularDifferentialsBar N ∧
  primitive q.small (series p g) ≠ 0

theorem test_of_torsion [hN : Fact N.Prime] (hc : HeckeOperatorsCommuteBar N)
    (ho : 2 < p) (P : Pole N p) (q : Parameter P) (t : HeckeAlg)
    (hfin : IsOfFinAddOrder (heckeEvalBar hc t (P.D (deg_cuspInftyBar N))))
    (h : ∃ f : Lat N, ∃ n : ℕ, 0 < n ∧ aZ (t • f) n ≠ 0) :
    ∃ A U f g, Obstruction P q A U f g := by
  obtain ⟨s,hs,hdet⟩ := kill_and_detect hc _ t hfin h
  obtain ⟨f,hf⟩ := one_nonzero_primitive aZ (step_actual N) s ho
    (show ‖(q.x : ℚ_[p])‖ < 1 from q.small) (PadicInt.coe_ne_zero.mpr q.nz) hdet
  obtain ⟨U,hU,hg⟩ := matched hc s
  refine ⟨_,U,f,s • f,hU,hs,hg f,regular f,regular _,?_⟩
  have he := scaled_eval q.small 1 (s • f)
  rw [map_one,one_mul,PadicInt.coe_one,one_mul] at he
  rwa [he]

end
end CuspDisk
