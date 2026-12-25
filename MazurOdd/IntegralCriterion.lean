import MazurOdd.PolynomialAction
import MazurOdd.NativeTarget
/-! Final implication with three algebraic inputs. The local parameter,
both specializations, every polynomial action and torsion vanishing
are deduced, without any local integral in the hypotheses. -/
noncomputable section
namespace CuspDisk.Generic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open ModularCurve AlgebraicCurve StablePlace CuspDisk.Infinity CuspDisk.Shrink
open CuspDisk.Points CuspDisk.Neron PowerSeries TrivSqZeroExt
open scoped KaehlerDifferential Classical
variable {N p : ℕ} [Fact N.Prime] [Fact p.Prime] {K : Type} [Field K]
variable [Algebra ℚ_[p] K] [Algebra L K]
variable {J : JZeroNeronIdentityComponent N}
open MazurDescent
variable {P : Pole N p} {z : Parameter P}

def signals (x : Pts J.comm (PS p)) (t : Test J p) : PS p :=
  (t.1.coordinates x t.2).snd

theorem signal_span (x : Pts J.comm (PS p)) (y : Y J) (h : Agrees K x y)
    (w : W J) (hw : w ∈ space J p) :
    coeffAt (algebraMap L K) (w y) ∈ Submodule.span K
      (Set.range fun t : Test J p => liftCoeff p K (signals x t)) := by
  unfold space at hw
  induction hw using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨t,rfl⟩ := hu
    change coeffAt _ (form (coord t.1 y t.2).snd) ∈ _
    rw [agree_coefficient _ _ h t.1 _ (coord_pt _ _) t.2]
    exact Submodule.subset_span (Set.mem_range_self t)
  | zero =>
    have hzero : coeffAt (N := N) (algebraMap L K) 0 = 0 := by
      funext n
      simp [coeffAt]
    rw [AddMonoidHom.zero_apply,hzero]
    exact zero_mem _
  | add a b _ _ ha hb =>
    have he : coeffAt (algebraMap L K) ((a+b) y) =
        coeffAt (algebraMap L K) (a y) + coeffAt (algebraMap L K) (b y) := by
      funext n
      simp [coeffAt]
    rw [he]
    exact add_mem ha hb
  | smul a b _ hb =>
    have he : coeffAt (algebraMap L K) ((a • b) y) =
        (algebraMap L K a) • coeffAt (algebraMap L K) (b y) := by
      funext n
      simp only [AddMonoidHom.smul_apply,coeffAt,← qExpansionDiffAlong_val_eq_diffQExpBar,
        map_smul,← HahnSeries.single_zero_mul_eq_smul,HahnSeries.coeff_single_mul,
        sub_zero,Pi.smul_apply,smul_eq_mul,map_mul]
    rw [he]
    exact Submodule.smul_mem _ _ hb

theorem integral_zero (a : Arc J K z) (ha : a.ι = algebraMap L K)
    (y : Y J) (h : Agrees K a.x y) (covers : Covers p y) (traces : Traces p y)
    (t : HeckeAlg) (ht : IsOfFinAddOrder
      (heckeEvalBar (heckeOperatorsCommuteBar N) t (P.D (deg_cuspInftyBar N)))) (f : Lat N) :
    primitive z.small (series p (t • f)) = 0 := by
  obtain ⟨x',y',h0,he,hg,hw⟩ := iterate a ha y h traces t
  obtain ⟨w,hs,hf⟩ := covers f
  have hh := signal_span x' y' hg w hs
  rw [hw w hs f hf,coeffAt_omega (p := p)] at hh
  have ht' : IsOfFinAddOrder (move (scalar p K) (move (atQ z.small).toRingHom x')) := by
    rw [he]
    obtain ⟨m,hm,hz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨m,hm,by rw [← map_nsmul,← map_nsmul,hz,map_zero,map_zero]⟩
  apply Shrink.span_zero (K := K) (ι := Test J p) z.small (signals x') _ _ hh
  rintro ⟨C,r⟩
  exact point_torsion C.j z.small C.e C.unit x' h0
    (torsion_over C.j z.small C.e C.unit x' h0 _ (scalar_inj p K) ht')
    _ (C.coordinates_eq _) r

def InputAt (N p : ℕ) [Fact N.Prime] [Fact p.Prime] : Prop :=
  ∃ (J : JZeroNeronIdentityComponent N) (d : Neighbourhood J p),
    ∀ y, GenericAt d y → Covers p y ∧ Traces p y

theorem vanish (geo : InputAt N p) (z : Parameter P)
    (t : HeckeAlg) (ht : IsOfFinAddOrder
      (heckeEvalBar (heckeOperatorsCommuteBar N) t (P.D (deg_cuspInftyBar N)))) (f : Lat N) :
    (∑' n : ℕ, (aZ (t • f) n : ℚ_[p]) * (z.x : ℚ_[p]) ^ n / (n : ℚ_[p])) = 0 := by
  obtain ⟨J,d,geom⟩ := geo
  let K := AlgebraicClosure ℚ_[p]
  let : Algebra L K := (IsAlgClosed.lift (R := ℚ) (S := L) (M := K)).toRingHom.toAlgebra
  obtain ⟨a,y,ha,hg,h⟩ := over_model K z d
  obtain ⟨hc,hr⟩ := geom y hg
  have he := scaled_eval z.small 1 (t • f)
  rw [map_one,one_mul,PadicInt.coe_one,one_mul,integral_zero a ha y h hc hr t ht f] at he
  exact he.symm

theorem pole_impossible (hn : N = 11 ∨ 17 ≤ N) (ho : 2 < p)
    (geo : InputAt N p) (P : Pole N p) (z : Parameter P) : False := by
  let hc := heckeOperatorsCommuteBar N
  obtain ⟨_,t,_,ht,_,hfin⟩ := arithmetic_descent N hn _ (P.fixed_D (deg_cuspInftyBar N))
  obtain ⟨f,hf⟩ := FLTAudit.CuspLog.one_nonzero_primitive aZ (step_actual N) t ho
    (show ‖(z.x : ℚ_[p])‖ < 1 from z.small) (PadicInt.coe_ne_zero.mpr z.nz)
    (detects_of_ker hc (ker_heckeEvalForms_latticeRestrict_eq_ker_heckeEvalBar N hc) t ht)
  exact hf (vanish geo z t hfin f)

/-- This criterion is parametrized by local integrals. -/
theorem conditional_goal
    (geo : ∀ (N p : ℕ) [Fact N.Prime] [Fact p.Prime],
      N = 11 ∨ 17 ≤ N → 2 < p → InputAt N p) : Frozen := by
  intro E hE K Q hp hn hs p hl ho hd
  let : Fact (addOrderOf Q).Prime := ⟨hp⟩
  let : Fact p.Prime := ⟨hl⟩
  obtain ⟨P,_,⟨z⟩⟩ := point_native hp (by omega) E Q rfl hs hd
  exact pole_impossible hn ho (geo _ _ hn ho) P z

end CuspDisk.Generic
