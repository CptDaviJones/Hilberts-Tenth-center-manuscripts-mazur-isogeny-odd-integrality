import Mathlib
/-! Three infinitesimally close coordinates. The map (e,x,y) ↦ x+y-e
is a ring homomorphism modulo the square of the difference ideal. -/
namespace CuspDisk.Triple
open IsLocalRing
noncomputable section
variable {A R : Type} [CommRing A] [CommRing R] (I : Ideal A)

def tri : Subring (A × A × A) where
  carrier := {t | Ideal.Quotient.mk I t.2.1 = Ideal.Quotient.mk I t.1 ∧
                  Ideal.Quotient.mk I t.2.2 = Ideal.Quotient.mk I t.1}
  one_mem' := ⟨rfl,rfl⟩
  zero_mem' := ⟨rfl,rfl⟩
  add_mem' := by
    rintro a b ⟨ha,hb⟩ ⟨hc,hd⟩
    exact ⟨(map_add _ _ _).trans (by rw [ha,hc,← map_add]; rfl),
           (map_add _ _ _).trans (by rw [hb,hd,← map_add]; rfl)⟩
  mul_mem' := by
    rintro a b ⟨ha,hb⟩ ⟨hc,hd⟩
    exact ⟨(map_mul _ _ _).trans (by rw [ha,hc,← map_mul]; rfl),
           (map_mul _ _ _).trans (by rw [hb,hd,← map_mul]; rfl)⟩
  neg_mem' := by
    rintro a ⟨ha,hb⟩
    exact ⟨(map_neg _ _).trans (by rw [ha,← map_neg]; rfl),
           (map_neg _ _).trans (by rw [hb,← map_neg]; rfl)⟩

def mid : tri I →+* A := (RingHom.fst A (A × A)).comp (tri I).subtype
def left : tri I →+* A :=
  (RingHom.fst A A).comp ((RingHom.snd A (A × A)).comp (tri I).subtype)
def right : tri I →+* A :=
  (RingHom.snd A A).comp ((RingHom.snd A (A × A)).comp (tri I).subtype)
def make (e f g : R →+* A)
    (hf : ∀ a, f a - e a ∈ I) (hg : ∀ a, g a - e a ∈ I) : R →+* tri I :=
  (e.prod (f.prod g)).codRestrict (tri I)
    (fun a => ⟨Ideal.Quotient.eq.mpr (hf a),Ideal.Quotient.eq.mpr (hg a)⟩)

theorem left_sub (x : tri I) : left I x - mid I x ∈ I := Ideal.Quotient.eq.mp x.2.1
theorem right_sub (x : tri I) : right I x - mid I x ∈ I := Ideal.Quotient.eq.mp x.2.2

def sum (J : Ideal A) (h : ∀ a ∈ I, ∀ b ∈ I, a*b ∈ J) : tri I →+* A ⧸ J where
  toFun x := Ideal.Quotient.mk J (left I x + right I x - mid I x)
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by rw [← map_add,map_add,map_add,map_add]; congr 1; ring
  map_mul' x y := by
    rw [← map_mul,Ideal.Quotient.eq,map_mul,map_mul,map_mul]
    convert J.neg_mem (J.add_mem
      (h _ (left_sub I x) _ (right_sub I y)) (h _ (right_sub I x) _ (left_sub I y))) using 1
    ring

variable [IsLocalRing A]
theorem lift_unit (hi : I ≠ ⊤) {a b : A} (h : a-b ∈ I) (hb : IsUnit b) : IsUnit a := by
  apply notMem_maximalIdeal.mp
  intro ha
  have hh := (maximalIdeal A).sub_mem ha (le_maximalIdeal hi h)
  rw [sub_sub_cancel] at hh
  exact notMem_maximalIdeal.mpr hb hh

theorem unit_mid (hi : I ≠ ⊤) : IsLocalHom (mid I) := by
  constructor
  intro x hx
  have hl := lift_unit I hi (left_sub I x) hx
  have hr := lift_unit I hi (right_sub I x) hx
  obtain ⟨u,hu⟩ := hx.exists_right_inv
  obtain ⟨v,hv⟩ := hl.exists_right_inv
  obtain ⟨w,hw⟩ := hr.exists_right_inv
  have aux (a b : A) (he : Ideal.Quotient.mk I a = Ideal.Quotient.mk I (mid I x))
      (hab : a*b = 1) : Ideal.Quotient.mk I b = Ideal.Quotient.mk I u := by
    apply (hx.map (Ideal.Quotient.mk I)).mul_left_cancel
    rw [← he,← map_mul,hab,he,← map_mul,hu]
  refine IsUnit.of_mul_eq_one (⟨(u,v,w),aux _ _ x.2.1 hv,aux _ _ x.2.2 hw⟩ : tri I) ?_
  exact Subtype.ext (Prod.ext hu (Prod.ext hv hw))

theorem local_tri (hi : I ≠ ⊤) : IsLocalRing (tri I) := by
  let : IsLocalHom (mid I) := unit_mid I hi
  apply of_isUnit_or_isUnit_one_sub_self
  intro x
  rcases isUnit_or_isUnit_one_sub_self (mid I x) with h | h
  · exact Or.inl (IsUnit.of_map (mid I) x h)
  · exact Or.inr (IsUnit.of_map (mid I) (1-x) (by rwa [map_sub,map_one]))

end
end CuspDisk.Triple
