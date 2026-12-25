import MazurOdd.BadOpen
import Theorems.Thm_AlgebraicGeometry_RelEffCartierDiv_isInvertible_I_ofPoint_of_range_subset
import Theorems.Thm_AlgebraicGeometry_RelEffCartierDiv_nonempty_pullback_ofPoint_lineBundle_iso_and_idealModule_iso_of_range_subset
/-! Moving section minus fixed section, in the smooth locus only. The ambient
curve over the integers need not be smooth. -/
noncomputable section
namespace CuspDisk.Generic.Fibre
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open NeronModelInfra GoodReductionJacobian ModularCurve AlgebraicGeometry.RelPicard
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve IsLocalRing CuspDisk.Infinity CuspDisk.Neron
open StablePlace MazurDescent CuspDisk.Points CuspDisk.Shrink
open scoped Classical
variable {N p : ℕ} [Fact N.Prime] [Fact p.Prime]
variable {C T S : Scheme.{0}} {c : C ⟶ Spec (CommRingCat.of ℤ)}
  {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℤ))) c}
  {t : T ⟶ Spec (CommRingCat.of ℤ)} {s : S ⟶ Spec (CommRingCat.of ℤ)}
  {D : RelativePic0Designation ℤ c}
variable {R : Type} [CommRing R] {K : Type} [Field K]


def graphDiff [IsSeparated c] (u v : SchemeHomOver t c) : (pullback c t).Modules :=
  (RelEffCartierDiv.ofPoint c u.1 u.2).lineBundle ⊗
  (RelEffCartierDiv.ofPoint c v.1 v.2).idealModule

theorem graph_inv [IsSeparated c] (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)]
    (u v : SchemeHomOver t c) (hu : Set.range u.1.base ⊆ (U : Set C))
    (hv : Set.range v.1.base ⊆ (U : Set C)) :
    Scheme.Modules.IsInvertible (graphDiff u v) :=
  (RelEffCartierDiv.isInvertible_I_ofPoint_of_range_subset c U t _ u.2 hu).isInvertible_invModule.tensor
    (RelEffCartierDiv.isInvertible_I_ofPoint_of_range_subset c U t _ v.2 hv).isInvertible_module

def overComp (u : SchemeHomOver t c) (ψ : SchemeHomOver s t) : SchemeHomOver s c :=
  ⟨ψ.1 ≫ u.1,by rw [Category.assoc,u.2,ψ.2]⟩

theorem graph_map [IsSeparated c] (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)]
    (u v : SchemeHomOver t c) (hu : Set.range u.1.base ⊆ (U : Set C))
    (hv : Set.range v.1.base ⊆ (U : Set C)) (ψ : SchemeHomOver s t) :
    Nonempty ((Scheme.Modules.pullback (baseChangeSnd c ψ)).obj (graphDiff u v) ≅
      graphDiff (overComp u ψ) (overComp v ψ)) := by
  obtain ⟨e⟩ := (RelEffCartierDiv.nonempty_pullback_ofPoint_lineBundle_iso_and_idealModule_iso_of_range_subset
    ℤ c U u hu ψ (overComp u ψ).2).1
  obtain ⟨f⟩ := (RelEffCartierDiv.nonempty_pullback_ofPoint_lineBundle_iso_and_idealModule_iso_of_range_subset
    ℤ c U v hv ψ (overComp v ψ).2).2
  exact ⟨Scheme.Modules.pullbackTensorObjIso _ _ _ ≪≫ (e ⊗ᵢ f)⟩

theorem graph_diag [IsSeparated c] (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)]
    (u v : SchemeHomOver t c) (hu : Set.range u.1.base ⊆ (U : Set C))
    (he : u.1 = v.1) : Nonempty (graphDiff u v ≅ 𝟙_ _) := by
  rw [show v = u from Subtype.ext he.symm]
  exact (RelEffCartierDiv.isInvertible_I_ofPoint_of_range_subset c U t _ u.2 hu).nonempty_module_tensor_invModule_iso.2

theorem local_rigid (L : (pullback c t).Modules) (hL : Scheme.Modules.IsInvertible L)
    [IsLocalRing R] {a : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of ℤ)} (ψ : SchemeHomOver a t) :
    Nonempty (((RigidifiedLineBundle.ofInvertible (ε := ε) L hL).pullbackAlong ψ).L ≅
      (Scheme.Modules.pullback (baseChangeSnd c ψ)).obj L) := by
  obtain ⟨e⟩ := RigidifiedLineBundle.nonempty_ofInvertible_pullbackAlong_iso (ε := ε) ψ hL
  let L' := (Scheme.Modules.pullback (baseChangeSnd c ψ)).obj L
  let hL' := hL.pullback (baseChangeSnd c ψ)
  let M : RigidifiedLineBundle c ε a :=
    { L := L', isInvertible := hL',
      rigidified := (hL'.pullback (rigSection c a ε)).nonempty_iso_tensorUnit_of_isLocalRing }
  obtain ⟨f⟩ := RigidifiedLineBundle.nonempty_ofInvertible_iso_of_rigidified M
  exact ⟨e ≪≫ f⟩

end CuspDisk.Generic.Fibre
