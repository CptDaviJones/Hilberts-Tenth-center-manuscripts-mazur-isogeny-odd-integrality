import MazurOdd.ChartGlue
import MazurOdd.CuspSection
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


theorem finite_proj (c : ModularCurve.LEG1aCert N) :
    gen c.pkg.Mη ≫ projM c.pkg =
    spec (genericFin N) ≫ ιFin ℤ (F N) (IgusaScheme.jFull N) := by
  let j := ιFin ℤ (F N) (IgusaScheme.jFull N)
  let f := projM c.pkg
  have hn : Nonempty (Scheme.Opens.toScheme (f ⁻¹ᵁ (j ''ᵁ ⊤))) := c.hne
  have hz : f (genericPoint c.pkg.Mη.C) ∈ (j ''ᵁ ⊤) :=
    ((genericPoint_spec c.pkg.Mη.C).mem_open_set_iff (f ⁻¹ᵁ (j ''ᵁ ⊤)).isOpen).mpr (by simpa using hn)
  unfold gen
  rw [Category.assoc]
  refine map_chart j f hz _ _ ?_
  apply CommRingCat.hom_ext
  ext1 a
  apply Subtype.ext
  exact (c.hMη a).trans (congrArg (fun x : M N => (x : LaurentSeries L))
    (baseChangeEquiv_one_tmul L (modularFunctionFieldFull N) (a : F N)).symm)

theorem cert_proj (c : ModularCurve.LEG1aCert N) :
    gen c.pkg.Mη ≫ projM c.pkg = genericPt N := by
  rw [finite_proj c]
  let j := IgusaScheme.jFull N
  have he : generic N = (embedF N).comp (chartAlgInf ℤ (F N) j).val.toRingHom := by
    ext1 r
    rw [generic_spec]
    exact (baseChangeEquiv_one_tmul L (modularFunctionFieldFull N) (r : F N)).symm
  unfold genericPt
  rw [he]
  exact glue_chart (embedF N) j

end CuspDisk.Generic.Fibre
