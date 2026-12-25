import Theorems.Thm_ModularCurve_coeffMap_diffQExpBar_heckeDiffBar_eq_qExpansion_latticeRestrictHom_heckeProj_heckeGen
import MazurOdd.IntLatticeStep
import Theorems.Thm_ModularCurve_exists_coeffMap_diffQExpBar_eq_qExpansion
import Theorems.Thm_ModularCurve_diffQExpBar_injective_of_neZero

/-! Algebraic realization of the integral q-expansion, including its negative
part. This uses a complex embedding only for FLT's existence theorem. -/
namespace CuspDisk
noncomputable section
open ModularCurve AlgebraicCurve
open scoped KaehlerDifferential Classical
abbrev Qbar := AlgebraicClosure ℚ
abbrev Omega (N : ℕ) [NeZero N] := Ω[modularFunctionFieldBar N⁄Qbar]
variable {N : ℕ} [NeZero N]
def emb : Qbar →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := Qbar) (M := ℂ)).toRingHom
def Represents (f : Lat N) (ω : Omega N) : Prop :=
  coeffMap emb (diffQExpBar N ω) = HahnSeries.ofPowerSeries ℤ ℂ
    (UpperHalfPlane.qExpansion 1 f.val)

theorem represents_ex (f : Lat N) : ∃ ω : Omega N, Represents f ω := by
  apply exists_coeffMap_diffQExpBar_eq_qExpansion N emb f.val
  intro n
  exact ⟨(aZ f n : Qbar), (map_intCast emb _).trans (cast_aZ f n)⟩

theorem represents_unique {f : Lat N} {ω η : Omega N}
    (hω : Represents f ω) (hη : Represents f η) : ω = η :=
  diffQExpBar_injective_of_neZero N (coeffMap_injective emb.injective (hω.trans hη.symm))

def omegaAux (f : Lat N) : Omega N := (represents_ex f).choose
theorem represents_aux (f : Lat N) : Represents f (omegaAux f) := (represents_ex f).choose_spec

theorem omega_add (f g : Lat N) : omegaAux (f + g) = omegaAux f + omegaAux g := by
  apply represents_unique (represents_aux _)
  have h := represents_aux f
  have k := represents_aux g
  unfold Represents at *
  rw [map_add,map_add,h,k,← map_add]
  apply congrArg
  rw [Submodule.coe_add, FunLike.coe_add]
  symm
  exact ModularForm.qExpansion_add one_pos
    (CongruenceSubgroup.one_mem_strictPeriods_Gamma0 N) f.val g.val

def omega (N : ℕ) [NeZero N] : Lat N →+ Omega N where
  toFun := omegaAux
  map_add' := omega_add
  map_zero' := by
    have h := omega_add (N := N) 0 0
    rw [add_zero] at h
    exact (add_left_cancel ((add_zero _).trans h)).symm

theorem represents (f : Lat N) : Represents f (omega N f) := represents_aux f

theorem omega_coeff (f : Lat N) (n : ℕ) :
    (diffQExpBar N (omega N f)).coeff (n : ℤ) = (aZ f n : Qbar) := by
  apply emb.injective
  rw [map_intCast,cast_aZ,← coeffMap_coeff]
  have h := represents f
  unfold Represents at h
  rw [h,HahnSeries.ofPowerSeries_apply_coeff]
  rfl

theorem omega_series (f : Lat N) :
    diffQExpBar N (omega N f) =
    HahnSeries.ofPowerSeries ℤ Qbar (PowerSeries.mk fun n => (aZ f n : Qbar)) := by
  ext i
  rcases le_or_gt 0 i with hi|hi
  · lift i to ℕ using hi
    rw [omega_coeff,HahnSeries.ofPowerSeries_apply_coeff,PowerSeries.coeff_mk]
  · have h := represents f
    unfold Represents at h
    apply emb.injective
    rw [← coeffMap_coeff,h,ofPowerSeries_coeff_of_neg _ hi,ofPowerSeries_coeff_of_neg _ hi,map_zero]

theorem omega_gen (f : Lat N) (r : Nat.Primes) :
    heckeDiffBar N r (omega N f) = omega N (heckeGen r • f) := by
  apply represents_unique _ (represents _)
  exact coeffMap_diffQExpBar_heckeDiffBar_eq_qExpansion_latticeRestrictHom_heckeProj_heckeGen
    N emb r (omega N f) f (represents f)

end
end CuspDisk
