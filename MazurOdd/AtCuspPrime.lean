import MazurOdd.CuspSection
/-! Localization at the closed point of the integral infinity section.
In particular, no prime of the base is inverted in advance. -/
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
set_option maxHeartbeats 2000000

open PowerSeries

def evalDisk (N p : ℕ) [Fact N.Prime] [Fact p.Prime] : InfRing N →+* ℤ_[p] :=
  constantCoeff.comp (disk N p)

theorem eval_eq : evalDisk N p = (algebraMap ℤ ℤ_[p]).comp (epsRing N) := by
  ext1 a
  change constantCoeff (PowerSeries.map (Int.castRingHom ℤ_[p]) (chart N a)) =
    algebraMap ℤ ℤ_[p] (constantCoeff (chart N a))
  rw [← coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff]
  simp

def cuspPrime (N p : ℕ) [Fact N.Prime] [Fact p.Prime] : Ideal (InfRing N) :=
  Ideal.comap (evalDisk N p) (maximalIdeal ℤ_[p])

instance cuspPrime_prime : (cuspPrime N p).IsPrime := Ideal.IsPrime.comap _

abbrev Stalk (N p : ℕ) [Fact N.Prime] [Fact p.Prime] :=
  Localization.AtPrime (cuspPrime N p)

theorem denom_unit (s : (cuspPrime N p).primeCompl) :
    IsUnit (constantCoeff (disk N p s.val)) :=
  IsLocalRing.notMem_maximalIdeal.mp (show evalDisk N p s.val ∉ maximalIdeal ℤ_[p] from s.property)

theorem denom_disk (s : (cuspPrime N p).primeCompl) :
    IsUnit (disk N p s.val) := isUnit_iff_constantCoeff.mpr (denom_unit s)

theorem denom_generic (s : (cuspPrime N p).primeCompl) :
    IsUnit (generic N s.val) := by
  have he : generic N = (embedF N).comp
      (chartAlgInf ℤ (F N) (IgusaScheme.jFull N)).val.toRingHom := by
    ext1 r
    rw [generic_spec]
    exact (baseChangeEquiv_one_tmul L (modularFunctionFieldFull N) (r : F N)).symm
  rw [he,RingHom.comp_apply,isUnit_iff_ne_zero]
  intro hz
  have ha : s.val = 0 := Subtype.ext ((embedF N).injective (hz.trans (map_zero _).symm))
  exact (denom_disk s).ne_zero (by rw [ha,map_zero])

def toDisk (N p : ℕ) [Fact N.Prime] [Fact p.Prime] : Stalk N p →+* PS p :=
  IsLocalization.lift (denom_disk (N := N) (p := p))
def toField (N p : ℕ) [Fact N.Prime] [Fact p.Prime] : Stalk N p →+* M N :=
  IsLocalization.lift (denom_generic (N := N) (p := p))
def toOrigin (N p : ℕ) [Fact N.Prime] [Fact p.Prime] : Stalk N p →+* ℤ_[p] :=
  constantCoeff.comp (toDisk N p)

theorem disk_comp : (toDisk N p).comp (algebraMap (InfRing N) (Stalk N p)) = disk N p := by
  unfold toDisk
  exact IsLocalization.lift_comp (S := Stalk N p) (M := (cuspPrime N p).primeCompl)
    (g := disk N p) (denom_disk (N := N) (p := p))
theorem field_comp : (toField N p).comp (algebraMap (InfRing N) (Stalk N p)) = generic N := by
  unfold toField
  exact IsLocalization.lift_comp (S := Stalk N p) (M := (cuspPrime N p).primeCompl)
    (g := generic N) (denom_generic (N := N) (p := p))
theorem origin_comp : (toOrigin N p).comp (algebraMap (InfRing N) (Stalk N p)) = evalDisk N p := by
  rw [toOrigin,RingHom.comp_assoc,disk_comp]; rfl

instance origin_local : IsLocalHom (toOrigin N p) := by
  constructor
  intro r hr
  obtain ⟨⟨a,s⟩,h⟩ := IsLocalization.surj (cuspPrime N p).primeCompl r
  let i := algebraMap (InfRing N) (Stalk N p)
  change r * i s.val = i a at h
  have ho (b : InfRing N) : toOrigin N p (i b) = evalDisk N p b :=
    DFunLike.congr_fun origin_comp b
  have hu : IsUnit (evalDisk N p a) := by
    rw [← ho,← h,map_mul,ho]
    exact hr.mul (denom_unit s)
  have ha : a ∈ (cuspPrime N p).primeCompl := IsLocalRing.notMem_maximalIdeal.mpr hu
  have hh : IsUnit (r * i s.val) := h.symm ▸ (IsLocalization.map_units (Stalk N p)
    (⟨a,ha⟩ : (cuspPrime N p).primeCompl))
  exact isUnit_of_mul_isUnit_left hh


end CuspDisk.Generic.Fibre
