import MazurOdd.CenterOmega
import MazurOdd.CenterOrder
import MazurOdd.Depth
import Theorems.Thm_LaurentSeries_derivative_mul

/-! Compare the universal first variation on the geometric field with the
variation T ↦ T + εT of the formal disk. A fixed parameter 1/j is used to
write one-forms as scalar multiples over the function field. -/
noncomputable section
namespace CuspDisk.Generic
open ModularCurve AlgebraicCurve StablePlace CuspDisk.Infinity CuspDisk.Shrink
open PowerSeries TrivSqZeroExt
open scoped KaehlerDifferential Classical
variable {N : ℕ} [NeZero N] {p : ℕ} [Fact p.Prime]
variable {A B : Type} [CommRing A] [CommRing B]
variable {K : Type} [Field K]

def twist (i : A →+* B) (b : B) : DualNumber A →+* DualNumber B where
  toFun x := ⟨i x.fst,i x.snd * b⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp [add_mul]
  map_mul' x y := by
    refine TrivSqZeroExt.ext (map_mul i x.fst y.fst) ?_
    simp only [snd_mk,snd_mul,fst_mk,smul_eq_mul,op_smul_eq_mul,map_add,map_mul]
    ring

def jetLS (K : Type) [Field K] : LaurentSeries K →+* DualNumber (LaurentSeries K) where
  toFun f := ⟨f,thetaL K f⟩
  map_zero' := by ext <;> simp
  map_one' := by
    refine TrivSqZeroExt.ext rfl ?_
    change thetaL K 1 = 0
    have h := LaurentSeries.derivative_mul (1:LaurentSeries K) 1
    rw [one_mul,one_mul,mul_one] at h
    rw [thetaL_apply,show LaurentSeries.derivative K 1 = 0 from
      add_left_cancel ((add_zero _).trans h).symm,mul_zero]
  map_add' x y := by ext <;> simp
  map_mul' x y := by
    refine TrivSqZeroExt.ext rfl ?_
    simp only [snd_mk,snd_mul,fst_mk,smul_eq_mul,op_smul_eq_mul,thetaL_apply,
      LaurentSeries.derivative_mul]
    ring

theorem theta_coeff (f : LaurentSeries K) (n : ℤ) :
    (thetaL K f).coeff n = (n:K) * f.coeff n := by
  rw [thetaL_apply,HahnSeries.coeff_single_mul,one_mul,deriv_ls,sub_add_cancel,
    Int.cast_sub,Int.cast_one,sub_add_cancel]

def fieldIncl (N : ℕ) [NeZero N] : M N →+* LaurentSeries L :=
  (modularFunctionFieldBar N).toSubfield.subtype

def δ (N : ℕ) [NeZero N] : LaurentSeries L := thetaL L (fieldIncl N (jBar N)⁻¹)

theorem δ_ne (N : ℕ) [NeZero N] : δ N ≠ 0 := by
  have he : fieldIncl N (jBar N)⁻¹ = coeffEmb L (asQ reciprocal) := by
    rw [reciprocal_eq,map_inv₀,map_inv₀]
    rfl
  rw [δ,he,theta_int]
  exact fun h => denom_ne (asQ_inj ((coeffEmb L).injective
    (h.trans (map_zero _).symm) |>.trans (map_zero asQ).symm))

def speed (f : M N) : M N := (diff_basis (KaehlerDifferential.D L (M N) f)).choose

theorem speed_eq (f : M N) : fieldIncl N (speed f) * δ N = thetaL L (fieldIncl N f) := by
  have he : KaehlerDifferential.D L (M N) f =
      speed f • KaehlerDifferential.D L (M N) (jBar N)⁻¹ :=
    (diff_basis _).choose_spec
  have h := isQExpansionDiffAlong_qExpansionDiffAlong (modularFunctionFieldBar N).val
  have e := congrArg (qExpansionDiffAlong (modularFunctionFieldBar N).val) he
  rw [h.1,h.2,h.1] at e
  exact e.symm

def jetField (N : ℕ) [NeZero N] : M N →+* DualNumber (M N) where
  toFun f := ⟨f,speed f⟩
  map_zero' := by
    refine TrivSqZeroExt.ext rfl ?_
    change speed (0:M N) = 0
    apply (fieldIncl N).injective
    apply mul_right_cancel₀ (δ_ne N)
    rw [speed_eq,map_zero,map_zero,zero_mul]
  map_one' := by
    refine TrivSqZeroExt.ext rfl ?_
    change speed (1:M N) = 0
    apply (fieldIncl N).injective
    apply mul_right_cancel₀ (δ_ne N)
    rw [speed_eq,map_zero,zero_mul,map_one]
    exact congrArg TrivSqZeroExt.snd (map_one (jetLS L))
  map_add' x y := by
    refine TrivSqZeroExt.ext rfl ?_
    change speed (x+y) = speed x + speed y
    apply (fieldIncl N).injective
    apply mul_right_cancel₀ (δ_ne N)
    rw [speed_eq,map_add,map_add,map_add,add_mul,speed_eq,speed_eq]
  map_mul' x y := by
    refine TrivSqZeroExt.ext rfl ?_
    simp only [snd_mk,snd_mul,fst_mk,smul_eq_mul,op_smul_eq_mul]
    apply (fieldIncl N).injective
    apply mul_right_cancel₀ (δ_ne N)
    rw [speed_eq,map_mul (fieldIncl N),map_add (fieldIncl N),map_mul (fieldIncl N),
      map_mul (fieldIncl N),add_mul,mul_assoc,speed_eq,
      mul_comm (fieldIncl N (speed x)),mul_assoc,speed_eq]
    simp only [thetaL_apply,LaurentSeries.derivative_mul]
    ring

end CuspDisk.Generic
