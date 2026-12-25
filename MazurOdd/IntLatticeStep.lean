import MazurOdd.IntegralReduction
import Definitions.Def_ModularCurve_HeckeProj
import Definitions.Def_CuspForm_HeckeLocal
import Definitions.Def_CuspForm_HeckeEvalForms
import Definitions.Def_ModularCurve_HeckeModule
import Theorems.Thm_CongruenceSubgroup_one_mem_strictPeriods_Gamma0
import Theorems.Thm_CuspForm_mem_intLattice_iff
import Theorems.Thm_CuspForm_qCoeff_zero
import Theorems.Thm_ModularFormClass_eq_of_forall_qCoeff_eq
import Theorems.Thm_ModularFormClass_qCoeff_heckeT
import Theorems.Thm_ModularFormClass_qCoeff_heckeU

/-! Actual weight two integral lattice over FLT. -/
namespace CuspDisk
noncomputable section
open FLTAudit.CuspLog ModularCurve
open scoped Classical

abbrev Forms (N : ℕ) := CuspForm (CongruenceSubgroup.Gamma0 N) 2
abbrev Lat (N : ℕ) := ↥(CuspForm.intLattice N 2)
variable {N : ℕ} [NeZero N]
def opLat (N : ℕ) [NeZero N] : HeckeAlg →+* Module.End ℤ (Lat N) :=
  (CuspForm.latticeActionHom N ∅).comp (heckeProj N)
scoped instance latModule (N : ℕ) [NeZero N] : Module HeckeAlg (Lat N) :=
  Module.compHom (Lat N) (opLat N)

theorem lat_apply (t : HeckeAlg) (f : Lat N) :
    (t • f).val = (heckeProj N t).val f.val := rfl

omit [NeZero N] in
def aZ (f : Lat N) (n : ℕ) : ℤ :=
  ((CuspForm.mem_intLattice_iff f.val).mp f.property n).choose

omit [NeZero N] in
theorem cast_aZ (f : Lat N) (n : ℕ) : (aZ f n : ℂ) = ModularFormClass.qCoeff f.val n :=
  ((CuspForm.mem_intLattice_iff f.val).mp f.property n).choose_spec.symm

omit [NeZero N] in
theorem aZ_zero (f : Lat N) : aZ f 0 = 0 := by
  apply Int.cast_injective (α := ℂ)
  rw [cast_aZ,CuspForm.qCoeff_zero,Int.cast_zero]

theorem ext_aZ (f g : Lat N) (h : ∀ n, aZ f n = aZ g n) : f = g := by
  apply Subtype.ext
  apply ModularFormClass.eq_of_forall_qCoeff_eq (CongruenceSubgroup.one_mem_strictPeriods_Gamma0 N)
  intro n
  rw [← cast_aZ,← cast_aZ,h]

theorem step_actual (N : ℕ) [Fact N.Prime] : IntegralStep N (aZ (N := N)) := by
  intro f r n
  have H := CongruenceSubgroup.one_mem_strictPeriods_Gamma0 N
  have hdiv := Nat.prime_dvd_prime_iff_eq r.2 (Fact.out : N.Prime)
  apply Int.cast_injective (α := ℂ)
  change ((aZ ((heckeGen r) • f) n : ℤ) : ℂ) = _
  rw [cast_aZ,lat_apply,Nat.mul_comm r.val n]
  by_cases h : r.val ∣ N
  · have he := hdiv.mp h
    rw [heckeProj_heckeGen_of_dvd r h,CuspForm.heckeAlgebra.coe_U,
      CuspForm.coe_heckeULin_apply,ModularFormClass.qCoeff_heckeU _ H r.2.ne_zero,
      ModularForm.coeffHeckeU_apply,if_neg (fun ha => ha.2 he),add_zero,cast_aZ]
  · have hne := mt hdiv.mpr h
    rw [heckeProj_heckeGen_of_not_dvd r h,CuspForm.heckeAlgebra.coe_T,
      CuspForm.coe_heckeTLin_apply,ModularFormClass.qCoeff_heckeT _ H r.2.ne_zero,
      ModularForm.coeffHeckeT_apply, Int.cast_add, cast_aZ]
    simp only [hne, ne_eq, not_false_eq_true, and_true, Int.reduceSub, zpow_one]
    split <;> simp [cast_aZ]

theorem detects_of_ker (hc : HeckeOperatorsCommuteBar N)
    (hker : RingHom.ker ((CuspForm.latticeRestrictHom N ∅).toRingHom.comp
      (CuspForm.heckeEvalForms N 2)) = RingHom.ker (heckeEvalBar hc))
    (t : HeckeAlg) (ht : heckeEvalBar hc t ≠ 0) :
    ∃ f : Lat N, ∃ n : ℕ, 0 < n ∧ aZ (t • f) n ≠ 0 := by
  by_contra! h
  apply ht
  rw [← RingHom.mem_ker,← hker,RingHom.mem_ker]
  apply Subtype.ext
  apply LinearMap.ext
  intro f
  change t • (f : Lat N) = (0 : Lat N)
  apply ext_aZ
  intro n
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · rw [aZ_zero,aZ_zero]
  · rw [h f n hn]
    apply Int.cast_injective (α := ℂ)
    rw [cast_aZ]
    change (↑(0:ℤ) : ℂ) = ModularFormClass.qCoeff (0 : Forms N) n
    simp [ModularFormClass.qCoeff,CuspForm.coe_zero,UpperHalfPlane.qExpansion_zero]

end
end CuspDisk
