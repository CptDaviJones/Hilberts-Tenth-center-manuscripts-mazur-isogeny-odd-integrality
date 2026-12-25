import MazurOdd.JetBridge
import MazurOdd.ArcComparison
/-! Pulling invariant differentials back using only the generic point.
This is a purely algebraic condition, independent of any integration. -/
noncomputable section
namespace CuspDisk.Generic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open ModularCurve AlgebraicCurve StablePlace CuspDisk.Infinity CuspDisk.Shrink
open CuspDisk.Points CuspDisk.Neron PowerSeries TrivSqZeroExt
open scoped KaehlerDifferential Classical
variable {N p : ℕ} [Fact N.Prime] [Fact p.Prime] {K : Type} [Field K]
variable [Algebra ℚ_[p] K] [Algebra L K]
variable {J : JZeroNeronIdentityComponent N}

def tangent (y : Pts J.comm (M N)) : Pts J.comm (DualNumber (M N)) :=
  move (jetField N) y - move (inc (M N)) y

def Agrees (K : Type) [Field K] [Algebra ℚ_[p] K] [Algebra L K]
    (x : Pts J.comm (PS p)) (y : Pts J.comm (M N)) : Prop :=
  move (ιP K p) x = move (ιM K N) y

theorem agree_jet (x : Pts J.comm (PS p)) (y : Pts J.comm (M N)) (h : Agrees K x y) :
    move (twist (ιP K p) 1) (velocity x) =
    move (twist (ιM K N) (γ N K)) (tangent y) := by
  have hp : (twist (ιP K p) 1).comp (inc (PS p)) =
      (inc (LaurentSeries K)).comp (ιP K p) := by
    ext a <;> simp [inc,twist]
  have hm : (twist (ιM K N) (γ N K)).comp (inc (M N)) =
      (inc (LaurentSeries K)).comp (ιM K N) := by
    ext a <;> simp [inc,twist]
  unfold Agrees at h
  rw [velocity,AddMonoidHom.sub_apply,tangent,map_sub,map_sub,← move_comp,← move_comp,
    ← move_comp,← move_comp,jetP,jetM,hp,hm,move_comp,move_comp,move_comp,move_comp,h]

theorem tangent_coord (K : Type) [Field K] [Algebra ℚ_[p] K] [Algebra L K]
    (C : Chart J.comm p) (y : Pts J.comm (M N)) :
    ∃ v : C.R →+* DualNumber (M N), pt C.j J.comm v = tangent y := by
  let i := ιM K N
  let b := (ιP K p).comp (PowerSeries.C.comp C.e)
  obtain ⟨e,he⟩ := lift_of_map C.j i (0 : Pts J.comm (M N)) b (by
    unfold b
    rw [← move_pt,← move_pt,C.unit,map_zero,map_zero,map_zero])
  apply lift_of_map C.j (baseDual (M N)) (tangent y) e
  rw [he,tangent,map_sub,← move_comp,← move_comp]
  exact sub_eq_zero.mpr rfl

theorem agree_coefficient (x : Pts J.comm (PS p)) (y : Pts J.comm (M N)) (h : Agrees K x y)
    (C : Chart J.comm p) (v : C.R →+* DualNumber (M N))
    (hv : pt C.j J.comm v = tangent y) (r : C.R) :
    coeffAt (algebraMap L K) (form (v r).snd) =
      liftCoeff p K (C.coordinates x r).snd := by
  have h' := agree_jet x y h
  rw [← hv,← C.coordinates_eq x,move_pt,move_pt] at h'
  have he := congrArg TrivSqZeroExt.snd (DFunLike.congr_fun (inj C.j h') r)
  change ιP K p (C.coordinates x r).snd * 1 = ιM K N (v r).snd * γ N K at he
  rw [mul_one] at he
  funext n
  rw [coeffAt,form_coeff,← he,inclP_coeff]
  rfl

def pulled (C : Chart J.comm p) (v : C.R →+* DualNumber (M N)) :
    Submodule L (Omega N) := Submodule.span L (Set.range fun r => form (v r).snd)

theorem agree_span (x : Pts J.comm (PS p)) (y : Pts J.comm (M N)) (h : Agrees K x y)
    (C : Chart J.comm p) (v : C.R →+* DualNumber (M N))
    (hv : pt C.j J.comm v = tangent y) {w : Omega N} (hw : w ∈ pulled C v) :
    coeffAt (algebraMap L K) w ∈ velocities (M := J) K C x := by
  unfold pulled at hw
  induction hw using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨r,rfl⟩ := hu
    rw [agree_coefficient x y h C v hv r]
    exact Submodule.subset_span (Set.mem_range_self r)
  | zero =>
    have hzero : coeffAt (N := N) (algebraMap L K) 0 = 0 := by
      funext n
      simp [coeffAt]
    rw [hzero]
    exact zero_mem _
  | add a b _ _ ha hb =>
    have he : coeffAt (algebraMap L K) (a+b) =
        coeffAt (algebraMap L K) a + coeffAt (algebraMap L K) b := by
      funext n
      simp [coeffAt]
    rw [he]
    exact add_mem ha hb
  | smul a b _ hb =>
    have he : coeffAt (algebraMap L K) (a • b) =
        (algebraMap L K a) • coeffAt (algebraMap L K) b := by
      funext n
      simp only [coeffAt,← qExpansionDiffAlong_val_eq_diffQExpBar,map_smul,
        ← HahnSeries.single_zero_mul_eq_smul,HahnSeries.coeff_single_mul,sub_zero,
        Pi.smul_apply,smul_eq_mul,map_mul]
    rw [he]
    exact Submodule.smul_mem _ _ hb

end CuspDisk.Generic
