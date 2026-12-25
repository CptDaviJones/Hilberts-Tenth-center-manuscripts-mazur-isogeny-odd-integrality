import MazurOdd.DiskJ
import Definitions.Def_ModularCurve_DRModelPackage

/-! The entire normalized infinity chart over the integers embeds in Z[[q]].
This is stronger than integrality of just the constant term. The argument
works for composite levels too. -/
noncomputable section
namespace CuspDisk.Infinity
open PowerSeries ModularCurve AlgebraicCurve
open AlgebraicCurve.TwoChartIntegralModel
open scoped Classical
variable {N : ℕ} [NeZero N]

abbrev S := PowerSeries ℤ
abbrev E := LaurentSeries ℚ
abbrev F (N : ℕ) [NeZero N] := ↥(modularFunctionFieldFull N)
abbrev InfRing (N : ℕ) [NeZero N] := ↥(chartAlgInf ℤ (F N) (IgusaScheme.jFull N))
abbrev Fr := FractionRing S

def asQ : S →+* E := (laurentMap (Int.castRingHom ℚ)).comp (HahnSeries.ofPowerSeries ℤ ℤ)

theorem asQ_inj : Function.Injective asQ :=
  (laurentMap_injective (show Function.Injective (Int.castRingHom ℚ) from
    Int.cast_injective)).comp HahnSeries.ofPowerSeries_injective

def embedFr : Fr →+* E := IsFractionRing.lift asQ_inj
theorem embed_map (x : S) : embedFr (algebraMap S Fr x) = asQ x :=
  IsFractionRing.lift_algebraMap asQ_inj x

theorem jq_mul_X : jq * asQ X = asQ jNum := by
  rw [← laurentMap_jqInt,asQ,RingHom.comp_apply,RingHom.comp_apply,← map_mul,
      jqInt,HahnSeries.ofPowerSeries_X,mul_right_comm,HahnSeries.single_mul_single]
  simp

theorem divisor_eq (d : ℕ) [NeZero d] :
    qExpand ℚ d jq * asQ (X^d) = asQ (expand d (NeZero.ne d) jNum) := by
  have hh (f : S) : asQ (expand d (NeZero.ne d) f) = qExpand ℚ d (asQ f) := by
    rw [asQ,RingHom.comp_apply,RingHom.comp_apply,← expandPS,laurentMap_qExpand]
  have hx := hh X
  rw [expand_X] at hx
  rw [hx,hh,← map_mul,jq_mul_X]

theorem in_fr (x : F N) : ∃ t : Fr, embedFr t = (x : E) := by
  obtain ⟨x,hx⟩ := x
  change ∃ t, embedFr t = x
  unfold modularFunctionFieldFull at hx
  induction hx using IntermediateField.adjoin_induction with
  | mem t ht =>
    obtain ⟨d,hd,_,rfl⟩ := ht
    refine ⟨algebraMap S Fr (expand d (NeZero.ne d) jNum) / algebraMap S Fr (X^d),?_⟩
    rw [map_div₀,embed_map,embed_map]
    have hne : asQ (X^d) ≠ 0 := fun h =>
      pow_ne_zero d X_ne_zero (asQ_inj (h.trans (map_zero asQ).symm))
    exact (div_eq_iff hne).mpr (divisor_eq d).symm
  | algebraMap a =>
    exact ⟨(a : Fr),by rw [map_ratCast]; simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    exact ⟨u+v,map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    exact ⟨u*v,map_mul _ _ _⟩
  | inv x _ hx =>
    obtain ⟨u,rfl⟩ := hx
    exact ⟨u⁻¹,map_inv₀ _ _⟩

theorem lift_through {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
    (i : B →+* D) (hi : Function.Injective i) (f : A →+* D) (h : ∀ a, ∃ b, i b = f a) :
    ∃ g : A →+* B, ∀ a, i (g a) = f a := by
  choose g hg using h
  exact ⟨{ toFun := g
           map_zero' := hi (by rw [hg,map_zero,map_zero])
           map_one' := hi (by rw [hg,map_one,map_one])
           map_add' := fun a b => hi (by rw [hg,map_add,map_add,hg,hg])
           map_mul' := fun a b => hi (by rw [hg,map_mul,map_mul,hg,hg]) },hg⟩

theorem inv_j : ∃ y : S, asQ y = jq⁻¹ := by
  have h : IsUnit jNum := isUnit_iff_constantCoeff.mpr (by simp)
  obtain ⟨u,hu⟩ := h.exists_right_inv
  refine ⟨X*u,eq_inv_of_mul_eq_one_right ?_⟩
  rw [map_mul,← mul_assoc,jq_mul_X,← map_mul,hu,map_one]

theorem chart_exists (N : ℕ) [NeZero N] :
    ∃ φ : InfRing N →+* S, ∀ a, asQ (φ a) = ((a : F N) : E) := by
  let j := IgusaScheme.jFull N
  let A := Algebra.adjoin ℤ ({j⁻¹} : Set (F N))
  let ρ : F N →+* E := (modularFunctionFieldFull N).toSubfield.subtype
  obtain ⟨ψ,hψ⟩ := lift_through embedFr embedFr.injective ρ (in_fr (N := N))
  have hA (x : F N) (hx : x ∈ A) : ∃ y : S, asQ y = ρ x := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      have he : x = j⁻¹ := hx
      rw [he,map_inv₀]
      exact inv_j
    | algebraMap a => exact ⟨a,by rw [map_intCast,algebraMap_int_eq,Int.coe_castRingHom,map_intCast]⟩
    | add x y _ _ hx hy =>
      obtain ⟨u,hu⟩ := hx
      obtain ⟨v,hv⟩ := hy
      exact ⟨u+v,by rw [map_add,hu,hv,map_add]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨u,hu⟩ := hx
      obtain ⟨v,hv⟩ := hy
      exact ⟨u*v,by rw [map_mul,hu,hv,map_mul]⟩
  obtain ⟨φ,hφ⟩ := lift_through asQ asQ_inj (ρ.comp A.val.toRingHom)
    (fun x => hA x x.property)
  have he : (algebraMap S Fr).comp φ = ψ.comp (algebraMap A (F N)) := by
    ext x
    apply embedFr.injective
    rw [RingHom.comp_apply,RingHom.comp_apply,embed_map,hφ,hψ]
    rfl
  apply lift_through asQ asQ_inj
    (ρ.comp (chartAlgInf ℤ (F N) j).val.toRingHom)
  intro x
  have h : IsIntegral A (x : F N) := x.property
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (h.map_of_comp_eq φ ψ he)
  exact ⟨y,by rw [← embed_map,hy,hψ]; rfl⟩

end CuspDisk.Infinity
