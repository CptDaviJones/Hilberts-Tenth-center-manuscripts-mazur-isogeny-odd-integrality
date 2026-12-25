import MazurOdd.ValFamily
/-! Detect equality of two points over the algebraic closure using
almost all valuations. Only separatedness and an affine chart at the
identity are used. -/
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


def liftL (v : Pt N) : L →+* V v := (algebraMap L (Closure N)).codRestrict (V v) (by
  intro t
  rw [← (inclusion N).commutes t]
  change (inclusion N).toRingHom _ ∈ V v
  rw [← ValuationSubring.mem_comap,V_spec]
  exact v.algebraMap_mem' t)

def toκ (v : Pt N) : L →+* κ v := (red v).comp (liftL v)

def Sp (v : Pt N) (z : Pts J.comm (Closure N)) (b : Pts J.comm L) : Prop :=
  ∃ x : Pts J.comm ↥(V v), move (V v).subtype x = z ∧ move (red v) x = move (toκ v) b

variable {v : Pt N} {z z' : Pts J.comm (Closure N)} {b b' : Pts J.comm L}
theorem Sp.const (v : Pt N) (b : Pts J.comm L) :
    Sp v (move (algebraMap L (Closure N)) b) b :=
  ⟨move (liftL v) b,by rw [← move_comp]; rfl,by rw [← move_comp]; rfl⟩

theorem Sp.add (h : Sp v z b) (h' : Sp v z' b') : Sp v (z+z') (b+b') := by
  obtain ⟨x,g,r⟩ := h
  obtain ⟨x',g',r'⟩ := h'
  exact ⟨x+x',by rw [map_add,g,g'],by rw [map_add,r,r',map_add]⟩

theorem Sp.sub (h : Sp v z b) (h' : Sp v z' b') : Sp v (z-z') (b-b') := by
  obtain ⟨x,g,r⟩ := h
  obtain ⟨x',g',r'⟩ := h'
  exact ⟨x-x',by rw [map_sub,g,g'],by rw [map_sub,r,r',map_sub]⟩

theorem Sp.act {t : HeckeAlg} (h : Sp v z b) (T : Operator J t) : Sp v (T.action z) (T.action b) := by
  obtain ⟨x,g,r⟩ := h
  exact ⟨T.action x,by rw [T.natural,g],by rw [T.natural,r,← T.natural]⟩

theorem Sp.sum {ι : Type} (S : Finset ι) (x : ι → Pts J.comm (Closure N))
    (y : ι → Pts J.comm L) (h : ∀ i ∈ S, Sp v (x i) (y i)) :
    Sp v (∑ i ∈ S, x i) (∑ i ∈ S, y i) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp,by simp⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem lift_zero (C : Chart J.comm 2) (e : C.R →+* L) (he : pt C.j J.comm e = 0)
    (h : Sp v z 0) : ∃ f : C.R →+* V v,
      pt C.j J.comm ((V v).subtype.comp f) = z ∧
      (red v).comp f = (toκ v).comp e := by
  obtain ⟨x,g,r⟩ := h
  let : IsLocalHom (red v) := by unfold red; infer_instance
  obtain ⟨f,hf⟩ := lift_of_map C.j (red v) x ((toκ v).comp e) (by rw [r,← move_pt,he])
  refine ⟨f,by rw [← move_pt,hf,g],?_⟩
  apply inj C.j (hc := J.comm)
  rw [← move_pt,← move_pt,hf,he,r]

theorem generic_zero (h : ∀ᶠ v : Pt N in cofinite, Sp v z 0) : z = 0 := by
  let : Infinite (Pt N) := infinite_place_modularFunctionFieldBar N
  obtain ⟨C⟩ := chart_exists J.comm 2
  obtain ⟨e,he⟩ := FieldForm.unitK (K := L) C
  obtain ⟨v,hv⟩ := h.exists
  obtain ⟨f,hf,_⟩ := lift_zero C e he hv
  let g := (V v).subtype.comp f
  have heq : g = (algebraMap L (Closure N)).comp e := by
    ext1 r
    by_contra hn
    obtain ⟨w,hw,hu⟩ := (h.and (ev_unit _ (sub_ne_zero.mpr hn))).exists
    obtain ⟨a,ha,hr⟩ := lift_zero C e he hw
    have hh : (V w).subtype.comp a = g := inj C.j (ha.trans hf.symm)
    apply hu (a r - liftL w (e r))
    · change (V w).subtype (a r - liftL w (e r)) = _
      rw [map_sub]
      exact congrArg (fun t => t - algebraMap L (Closure N) (e r)) (DFunLike.congr_fun hh r)
    · rw [map_sub,sub_eq_zero]
      exact DFunLike.congr_fun hr r
  change pt C.j J.comm g = z at hf
  rw [← hf,heq,← move_pt,he,map_zero]

theorem generic_eq (h : ∀ᶠ v : Pt N in cofinite, ∃ d : Pts J.comm L, Sp v z d ∧ Sp v z' d) :
    z = z' := by
  apply sub_eq_zero.mp
  apply generic_zero
  filter_upwards [h] with v hv
  obtain ⟨d,h₁,h₂⟩ := hv
  simpa only [sub_self] using h₁.sub h₂

end Fibre
end CuspDisk.Generic
