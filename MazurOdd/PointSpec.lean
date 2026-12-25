import MazurOdd.FibrePlaces
/-! Specialization of the geometric generic point through the normalized
chart of the modular curve. -/
noncomputable section
namespace CuspDisk.Generic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open ModularCurve AlgebraicCurve StablePlace CuspDisk.Infinity CuspDisk.Shrink
open CuspDisk.Points CuspDisk.Neron PowerSeries TrivSqZeroExt
open scoped KaehlerDifferential Classical
variable {N p : ℕ} [Fact N.Prime] [Fact p.Prime] {K : Type} [Field K]
variable {J : JZeroNeronIdentityComponent N}

open Filter
namespace Fibre

open AlgebraicCurve.TwoChartIntegralModel MazurDescent

def aj (w : Pt N) : JZero N :=
  difference N w (cuspInftyBar N) ((degree_one w).trans (deg_cuspInftyBar N).symm)

def Full (d : Neighbourhood J p) : Prop :=
  ∀ (w : Pt N) (a : InfRing N →+* L), At w a →
    curve_point a (IsLocalRing.closedPoint L) ∈ Set.range d.u

theorem regular_w (w : Pt N) (hw : (jBar N)⁻¹ ∈ w.toValuationSubring)
    (r : InfRing N) : generic N r ∈ w.toValuationSubring := by
  let j := IgusaScheme.jFull N
  let A := Algebra.adjoin ℤ ({j⁻¹} : Set (F N))
  let V := w.toValuationSubring
  have mem (x : F N) (hx : x ∈ A) : embedF N x ∈ V := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      have he : x = j⁻¹ := hx
      rw [he]
      rw [map_inv₀]
      have hF : embedF N j = jBar N := by
        change (baseChangeEquiv L (modularFunctionFieldFull N))
          (TensorProduct.tmul ℚ (1 : L) j) = _
        rw [baseChangeEquiv_tmul,map_one,one_mul]
        rfl
      rw [hF]
      exact hw
    | algebraMap a =>
      rw [algebraMap_int_eq,Int.coe_castRingHom,map_intCast]
      exact intCast_mem _ a
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  let φ : A →+* V := (embedF N |>.comp A.val.toRingHom).codRestrict V fun x => mem x x.2
  have he : (algebraMap V (M N)).comp φ = (embedF N).comp (algebraMap A (F N)) := rfl
  have hi : IsIntegral A (r : F N) := r.property
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (hi.map_of_comp_eq φ _ he)
  change embedF N (r : F N) ∈ V
  rw [← ha]
  exact a.2


variable {w : Pt N} {v : Pt N} {i : M N →ₐ[L] Closure N}

theorem point_spec (d : Neighbourhood J p) (hd : Full d)
    (y : Y J) (hy : GenericAt d y) (hi : Above v i w)
    (hw : (jBar N)⁻¹ ∈ w.toValuationSubring) :
    Sp v (move i.toRingHom y) (rational J (aj w)) := by
  let A := w.toValuationSubring
  let g : InfRing N →+* A := (generic N).codRestrict A (regular_w w hw)
  let k := residue w (degree_one w)
  let : IsLocalHom k := residue_local w (degree_one w)
  have he : At w (k.comp g) := by
    intro r
    rw [← generic_spec]
    exact ⟨regular_w w hw r,(residue_eq w (degree_one w) (g r)).symm⟩
  let a := Spec.map (CommRingCat.ofHom g) ≫ ιInf ℤ (F N) (IgusaScheme.jFull N)
  have hk : spec k ≫ a = curve_point (k.comp g) := by
    unfold spec a curve_point
    rw [← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp]
  have hr : Set.range a ⊆ Set.range d.u := by
    rintro _ ⟨z,rfl⟩
    apply ((IsLocalRing.specializes_closedPoint z).map a.continuous).mem_open
      (IsOpenImmersion.isOpen_range d.u)
    have H := hd w _ he
    rw [← hk,Scheme.Hom.comp_apply] at H
    change a (PrimeSpectrum.comap k (IsLocalRing.closedPoint L)) ∈ _ at H
    rw [IsLocalRing.comap_closedPoint] at H
    exact H
  let b := IsOpenImmersion.lift d.u a hr
  have hb : b ≫ d.u = a := IsOpenImmersion.lift_fac d.u a hr
  let x := asPoint J (b ≫ d.β)
  have hg : move A.subtype x = y := by
    obtain ⟨z,hz,rfl⟩ := hy
    have hu : spec A.subtype ≫ b = z := by
      apply (cancel_mono d.u).mp
      rw [Category.assoc,hb,hz]
      unfold spec a genericPt
      rw [← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp]
      rfl
    rw [← hu,Category.assoc]
    rfl
  have hc : move k x = rational J (aj w) := by
    have hh := d.on_points w (degree_one w) _ he (spec k ≫ b)
      (by rw [Category.assoc,hb,hk])
    rw [Category.assoc] at hh
    exact hh
  refine ⟨move hi.lift x,?_,?_⟩
  · rw [← hg,← move_comp,← move_comp]
    rfl
  · have eq : (red v).comp hi.lift = (toκ v).comp k := by
      ext1 r
      rw [RingHom.comp_apply,RingHom.comp_apply,hi.res]
      exact congrArg (toκ v) (residue_eq _ _ r).symm
    rw [← hc,← move_comp,← move_comp,eq]

theorem ev_sp (d : Neighbourhood J p) (hd : Full d)
    (y : Y J) (hy : GenericAt d y) (i : M N →ₐ[L] Closure N) :
    ∀ᶠ v : Pt N in cofinite, ∀ w : Pt N, Above v i w →
      Sp v (move i.toRingHom y) (rational J (aj w)) := by
  filter_upwards [ev_any (i (jBar N)⁻¹)] with v h w hi
  exact point_spec d hd y hy hi ((hi.mem _).mp h)

end Fibre
end CuspDisk.Generic
