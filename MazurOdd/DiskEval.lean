import Mathlib.NumberTheory.Padics.WithVal
import Mathlib.RingTheory.PowerSeries.Evaluation
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.LaurentSeries
import Definitions.Def_ModularCurve_X0

/-! Evaluation of integral power series at a p-adically small point, and inversion of
a simple pole with integral numerator and unit constant. -/
namespace CuspDisk
noncomputable section
open PowerSeries Filter Topology
open scoped PowerSeries.WithPiTopology
variable {p : ℕ} [hp : Fact p.Prime]


theorem linear_padic : IsLinearTopology ℤ_[p] ℤ_[p] := by
  let I (r : ℝ) (hr : 0 < r) : Ideal ℤ_[p] :=
    { carrier := {x | ‖x‖ < r}
      zero_mem' := by simpa using hr
      add_mem' := fun {x y} hx hy => (PadicInt.nonarchimedean x y).trans_lt (max_lt hx hy)
      smul_mem' := fun a x hx => by
        change ‖a * x‖ < r
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one a)).trans_lt hx }
  constructor
  apply Metric.nhds_basis_ball.to_hasBasis
  · intro r hr
    refine ⟨I r hr, ?_, ?_⟩
    · convert Metric.ball_mem_nhds (0 : ℤ_[p]) hr using 1
      ext x
      simp [I,Metric.mem_ball]
    · intro x hx
      exact Metric.mem_ball.mpr (by simpa [I] using hx)
  · intro J h
    exact Metric.mem_nhds_iff.mp h

local instance : IsLinearTopology ℤ_[p] ℤ_[p] := linear_padic

def ev {x : ℤ_[p]} (hx : ‖x‖ < 1) : PowerSeries ℤ →+* ℤ_[p] :=
  PowerSeries.eval₂Hom (φ := Int.castRingHom ℤ_[p]) (a := x)
    continuous_of_discreteTopology (show HasEval x from tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx)

@[simp] theorem ev_X {x : ℤ_[p]} (hx : ‖x‖ < 1) : ev hx X = x := by
  unfold ev
  rw [coe_eval₂Hom,eval₂_X]

theorem ev_hasSum {x : ℤ_[p]} (hx : ‖x‖ < 1) (f : PowerSeries ℤ) :
    HasSum (fun n : ℕ => (f.coeff n : ℤ_[p]) * x ^ n) (ev hx f) := by
  unfold ev
  rw [coe_eval₂Hom]
  exact hasSum_eval₂ (φ := Int.castRingHom ℤ_[p]) (a := x)
    continuous_of_discreteTopology (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx) f

theorem hom_eq (e e' : PowerSeries ℤ →+* ℤ_[p]) (he : e X = e' X) (h : ‖e X‖ < 1) : e = e' := by
  have bound : ∀ n : ℕ, ∀ f : PowerSeries ℤ, ‖e f - e' f‖ ≤ ‖e X‖ ^ n := by
    intro n
    induction n with
    | zero => intro f; rw [pow_zero]; exact PadicInt.norm_le_one _
    | succ n ih =>
      intro f
      have hd : X ∣ f - C (constantCoeff f) := X_dvd_iff.mpr (by simp)
      obtain ⟨g,hg⟩ := hd
      have eC : e (C (constantCoeff f)) = e' (C (constantCoeff f)) := by
        have h1 : e.comp C = e'.comp C := Subsingleton.elim _ _
        exact DFunLike.congr_fun h1 _
      rw [sub_eq_iff_eq_add.mp hg,map_add,map_add,map_mul,map_mul,eC,← he,
        add_sub_add_right_eq_sub, ← mul_sub,norm_mul,pow_succ']
      exact mul_le_mul_of_nonneg_left (ih g) (norm_nonneg _)
  apply RingHom.ext
  intro f
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  exact le_antisymm (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one
    (norm_nonneg _) h) (fun n => bound n f)) (norm_nonneg _)

theorem inv_series (U : PowerSeries ℤ) (hu : constantCoeff U = 1) :
    ∃ G : PowerSeries ℤ, constantCoeff G = 0 ∧ G = X * U.subst G := by
  have hU : IsUnit U := isUnit_iff_constantCoeff.mpr (by rw [hu]; exact isUnit_one)
  obtain ⟨V,hV⟩ := isUnit_iff_exists_inv.mp hU
  have hv : constantCoeff V = 1 := by
    simpa [hu] using congrArg constantCoeff hV
  let P := V * X
  have h0 : constantCoeff P = 0 := by simp [P]
  have h1 : IsUnit (coeff 1 P) := by
    rw [show coeff 1 P = constantCoeff V from (coeff_succ_mul_X 0 V).trans
      (congrFun coeff_zero_eq_constantCoeff V),hv]
    exact isUnit_one
  let G := substInvOfIsUnit P h1
  have g0 : constantCoeff G = 0 := constantCoeff_substInvOfIsUnit P h1
  have gsub : HasSubst G := HasSubst.substInvOfIsUnit P h1
  let σ : PowerSeries ℤ →ₐ[ℤ] PowerSeries ℤ := substAlgHom gsub
  have hs : ⇑σ = subst (R := ℤ) G := coe_substAlgHom gsub
  have hσ : σ P = X := (congrFun hs P).trans (subst_substInvOfIsUnit_right P h0 h1)
  have hx : σ X = G := substAlgHom_X gsub
  refine ⟨G, g0, ?_⟩
  rw [← hs]
  rw [← hσ, ← map_mul, show P * U = X by unfold P; rw [mul_comm V, mul_assoc,
    mul_comm V, hV,mul_one],hx]

theorem ev_expanded {x : ℤ_[p]} (hx : ‖x‖ < 1) (N : ℕ) (hN : N ≠ 0)
    (hy : ‖x ^ N‖ < 1) (f : PowerSeries ℤ) :
    ev hx (expand N hN f) = ev hy f := by
  let e := (ev hx).comp (expand N hN (R := ℤ)).toRingHom
  have ex : e X = x ^ N := by simp [e]
  have eq := hom_eq e (ev hy) (ex.trans (ev_X hy).symm) (by rwa [ex])
  exact DFunLike.congr_fun eq f

theorem invert {y : ℤ_[p]} (hy : ‖y‖ < 1) (U : PowerSeries ℤ) (hu : constantCoeff U = 1) :
    ∃ (x : ℤ_[p]) (hx : ‖x‖ < 1), x = y * ev hx U ∧ ‖x‖ = ‖y‖ := by
  obtain ⟨G, h0, hG⟩ := inv_series U hu
  let x := ev hy G
  have hx : ‖x‖ < 1 := by
    unfold x
    rw [hG, map_mul,ev_X,mul_comm]
    exact PadicInt.norm_lt_one_mul hy
  have hg : HasSubst G := by
    exact HasSubst.of_constantCoeff_zero h0
  let e := (ev hy).comp (substAlgHom (R := ℤ) hg).toRingHom
  have ex : e X = x := congrArg (ev hy) (substAlgHom_X hg)
  have he := hom_eq e (ev hx) (ex.trans (ev_X hx).symm) (by rwa [ex])
  have eq : x = y * ev hx U := by
    calc
      x = ev hy (X * U.subst G) := congrArg (ev hy) hG
      _ = y * e U := by rw [map_mul,ev_X,← coe_substAlgHom hg]; rfl
      _ = _ := by rw [he]
  refine ⟨x,hx,eq,?_⟩
  have hU : IsUnit U := isUnit_iff_constantCoeff.mpr (by rw [hu]; exact isUnit_one)
  rw [eq,norm_mul,PadicInt.isUnit_iff.mp (hU.map (ev hx)),mul_one]

end
end CuspDisk
