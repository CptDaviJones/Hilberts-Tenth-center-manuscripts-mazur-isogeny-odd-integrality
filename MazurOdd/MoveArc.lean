import MazurOdd.ActualHecke
/-! Change the centre without changing the integral arc. A single
generic-point identity over the algebraic closure of Frac(Zp[[T]])
suffices; no translated identities are assumed. -/
noncomputable section
namespace CuspDisk.Generic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open ModularCurve AlgebraicCurve StablePlace CuspDisk.Infinity CuspDisk.Shrink
open CuspDisk.Points CuspDisk.Neron PowerSeries TrivSqZeroExt
open scoped KaehlerDifferential Classical
variable {N p : ℕ} [Fact N.Prime] [Fact p.Prime] {K : Type} [Field K]
variable {J : JZeroNeronIdentityComponent N}

open Filter MazurDescent
namespace Fibre
open scoped TensorProduct
variable {q : ℤ_[p]}

abbrev FrP (p : ℕ) [Fact p.Prime] := FractionRing (PS p)
abbrev World (p : ℕ) [Fact p.Prime] := AlgebraicClosure (FrP p)
def incP (p : ℕ) [Fact p.Prime] : PS p →+* World p :=
  (algebraMap (FrP p) (World p)).comp (algebraMap (PS p) (FrP p))
def toS (p : ℕ) [Fact p.Prime] : S →+* PS p := PowerSeries.map (Int.castRingHom ℤ_[p])

theorem incP_inj (p : ℕ) [Fact p.Prime] : Function.Injective (incP p) :=
  (algebraMap (FrP p) (World p)).injective.comp (IsFractionRing.injective _ _)

theorem toS_inj (p : ℕ) [Fact p.Prime] : Function.Injective (toS p) :=
  PowerSeries.map_injective _ Int.cast_injective

def fromFr (p : ℕ) [Fact p.Prime] : Fr →+* World p :=
  IsFractionRing.lift (g := (incP p).comp (toS p)) ((incP_inj p).comp (toS_inj p))

def Compatible (g : M N →+* World p) : Prop :=
  ∀ f : F N, g (realize f) = fromFr p (ratio N f)

/-- A single integral point extending the chosen geometric generic point. -/
def Extends (p : ℕ) [Fact p.Prime] (y : Y J) : Prop :=
  ∃ (x : Pts J.comm (PS p)) (g : M N →+* World p),
    Compatible g ∧ move (incP p) x = move g y

theorem formal_lift {R : Type} [Field R] [IsAlgClosed R]
    (k : PS p →+* R) (hk : Function.Injective k) :
    ∃ j : World p →+* R, j.comp (incP p) = k := by
  let f : FrP p →+* R := IsFractionRing.lift hk
  let : Algebra (FrP p) R := f.toAlgebra
  let j := IsAlgClosed.lift (R := FrP p) (S := World p) (M := R)
  refine ⟨j.toRingHom,?_⟩
  ext1 x
  change j (algebraMap (FrP p) (World p) (algebraMap (PS p) (FrP p) x)) = _
  rw [j.commutes]
  exact IsFractionRing.lift_algebraMap hk x

theorem normal_constants {R : Type} [Field R] [CharZero R] [CharZero K] [IsAlgClosed K]
    (k : K →+* R) (g : L →+* R) : ∃ e : L →+* K, k.comp e = g := by
  let a := (IsAlgClosed.lift (R := ℚ) (S := L) (M := K)).toRingHom
  let b := k.comp a
  let : Algebra L R := b.toAlgebra
  have : IsScalarTower ℚ L R := IsScalarTower.of_algebraMap_eq fun t => by
    change algebraMap ℚ R t = b (algebraMap ℚ L t)
    simp
  let u := g.toRatAlgHom
  refine ⟨a.comp (u.restrictNormal L).toRingHom,?_⟩
  ext1 t
  exact u.restrictNormal_commutes L t

theorem M_ext {R : Type} [Field R] (i j : M N →+* R)
    (hL : ∀ a : L, i (algebraMap L (M N) a) = j (algebraMap L (M N) a))
    (hF : ∀ a : F N, i (realize a) = j (realize a)) : i = j := by
  ext1 x
  let e := baseChangeEquiv L (modularFunctionFieldFull N)
  obtain ⟨a,rfl⟩ := e.surjective x
  induction a using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero,map_zero]
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  | tmul a b =>
    unfold e
    rw [baseChangeEquiv_tmul,map_mul,map_mul,hL]
    exact congrArg (_ * ·) (hF b)

variable [Algebra ℚ_[p] K] [CharZero K]
def sh (K : Type) [Field K] [Algebra ℚ_[p] K] (hq : ‖q‖ < 1) :
    PS p →+* LaurentSeries K := (ιP K p).comp (translate hq).toRingHom

theorem sh_inj (K : Type) [Field K] [Algebra ℚ_[p] K] (hq : ‖q‖ < 1) :
    Function.Injective (sh K hq) :=
  by
    intro f g h
    apply translate_inj hq
    apply PowerSeries.map_injective _ (scalar_inj p K)
    exact HahnSeries.ofPowerSeries_injective (Γ := ℤ) h

theorem moved (K : Type) [Field K] [CharZero K] [Algebra ℚ_[p] K] [IsAlgClosed K]
    (hq : ‖q‖ < 1) (x : Pts J.comm (PS p)) (y : Y J)
    (g : M N →+* World p) (hg : Compatible g) (he : move (incP p) x = move g y) :
    ∃ _ : Algebra L K, move (sh K hq) x = move (center K N hq) y := by
  let R := AlgebraicClosure (LaurentSeries K)
  let a := algebraMap (LaurentSeries K) R
  have : CharZero R := (RingHom.charZero_iff (a.comp (HahnSeries.C (Γ := ℤ) (R := K))).injective).mp inferInstance
  obtain ⟨j,hj⟩ := formal_lift (a.comp (sh K hq)) (a.injective.comp (sh_inj K hq))
  obtain ⟨e,he'⟩ := normal_constants (a.comp (HahnSeries.C (Γ := ℤ)))
    ((j.comp g).comp (algebraMap L (M N)))
  let : Algebra L K := e.toAlgebra
  refine ⟨this,?_⟩
  have hf : j.comp (fromFr p) =
      a.comp (IsFractionRing.lift (K := Fr) (local_inj K hq)) := by
    apply IsFractionRing.ringHom_ext (A := S)
    intro x
    rw [RingHom.comp_apply,RingHom.comp_apply,fromFr,
      IsFractionRing.lift_algebraMap,IsFractionRing.lift_algebraMap]
    exact DFunLike.congr_fun hj (toS p x)
  have hc : j.comp g = a.comp (center K N hq) := by
    apply M_ext
    · intro t
      rw [RingHom.comp_apply a,center_const]
      exact (DFunLike.congr_fun he' t).symm
    · intro f
      rw [RingHom.comp_apply,RingHom.comp_apply,hg,center_base]
      exact DFunLike.congr_fun hf (ratio N f)
  apply point_inj J a a.injective
  rw [← move_comp,← move_comp,← hc,← hj,move_comp,move_comp,he]

end Fibre
end CuspDisk.Generic
