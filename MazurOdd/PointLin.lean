import MazurOdd.Triple
import MazurOdd.PointOpen

/-! Linearization on an affine neighbourhood of the unit.
No coordinates, smoothness or good reduction hypothesis on the group. -/
noncomputable section
namespace CuspDisk.Points
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open GoodReductionJacobian.RelativeGroupLaw
variable {G : Scheme.{0}} {g : G ⟶ Spec (CommRingCat.of ℤ)}
  {L : RelativeGroupLaw ℤ g} {hc : L.IsCommutative}
variable {R A B D : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing D]

variable (j : Spec (CommRingCat.of R) ⟶ G) [IsOpenImmersion j]
open CuspDisk.Triple

theorem coord_mod (hc : L.IsCommutative) (I : Ideal A) (f e : R →+* A) :
    move (Ideal.Quotient.mk I) (pt j hc f) = move (Ideal.Quotient.mk I) (pt j hc e) ↔
      ∀ a, f a - e a ∈ I := by
  rw [move_pt,move_pt,(inj j).eq_iff]
  exact ⟨fun h a => Ideal.Quotient.eq.mp (DFunLike.congr_fun h a),
    fun h => RingHom.ext fun a => Ideal.Quotient.eq.mpr (h a)⟩

theorem add_coord [IsLocalRing A] (I J : Ideal A) (hi : I ≠ ⊤)
    (h : ∀ a ∈ I, ∀ b ∈ I, a*b ∈ J)
    (e f k z : R →+* A)
    (he : pt j hc e = 0)
    (hf : ∀ a, f a - e a ∈ I) (hk : ∀ a, k a - e a ∈ I)
    (hz : pt j hc z = pt j hc f + pt j hc k) (r : R) :
    z r - (f r + k r - e r) ∈ J := by
  let : IsLocalHom (mid I) := unit_mid I hi
  let : IsLocalRing (tri I) := local_tri I hi
  have ee : ∀ a, e a - e a ∈ I := fun a => by simp
  let u := make I e f e hf ee
  let v := make I e e k ee hk
  let a := pt j hc u + pt j hc v
  have hm : move (mid I) a = pt j hc e := by
    unfold a
    rw [map_add,move_pt,move_pt]
    change pt j hc e + pt j hc e = _
    rw [he,add_zero]
  obtain ⟨w, hw⟩ := lift_of_map j _ a e hm
  have hw₀ : (mid I).comp w = e := by
    apply inj j (hc := hc)
    rw [← move_pt,hw,hm]
  have hw₁ : (left I).comp w = f := by
    apply inj j (hc := hc)
    rw [← move_pt,hw,show a = pt j hc u + pt j hc v from rfl,map_add,move_pt,move_pt]
    change pt j hc f + pt j hc e = _
    rw [he,add_zero]
  have hw₂ : (right I).comp w = k := by
    apply inj j (hc := hc)
    rw [← move_pt,hw,show a = pt j hc u + pt j hc v from rfl,map_add,move_pt,move_pt]
    change pt j hc e + pt j hc k = _
    rw [he,zero_add]
  have hsum : (sum I J h).comp w = (Ideal.Quotient.mk J).comp z := by
    apply inj j (hc := hc)
    rw [← move_pt,← move_pt,hw,hz,map_add]
    rw [map_add,move_pt,move_pt,move_pt,move_pt]
    have hu : (sum I J h).comp u = (Ideal.Quotient.mk J).comp f := by
      ext t
      change Ideal.Quotient.mk J (f t + e t - e t) = _
      rw [add_sub_cancel_right]
      rfl
    have hv : (sum I J h).comp v = (Ideal.Quotient.mk J).comp k := by
      ext t
      change Ideal.Quotient.mk J (e t + k t - e t) = _
      rw [add_sub_cancel_left]
      rfl
    rw [hu,hv]
  apply Ideal.Quotient.eq.mp
  rw [← hw₁,← hw₂,← hw₀]
  exact DFunLike.congr_fun hsum.symm r

theorem nsmul_coord [IsLocalRing A] [IsLocalRing B] (a : A →+* B) [IsLocalHom a]
    (I J : Ideal A) (hi : I ≠ ⊤) (h : ∀ x ∈ I, ∀ y ∈ I, x*y ∈ J)
    (e f : R →+* A) (he : pt j hc e = 0)
    (hf : ∀ r, f r - e r ∈ I) (ha : move a (pt j hc f) = 0)
    (n : ℕ) (z : R →+* A) (hz : pt j hc z = n • pt j hc f) (r : R) :
    z r - e r - n • (f r - e r) ∈ J := by
  induction n generalizing z with
  | zero =>
    have hze := inj j (hz.trans ((zero_smul _ _).trans he.symm))
    simp [hze]
  | succ n ih =>
    obtain ⟨y,hy⟩ := lift_of_map j a (n • pt j hc f) (a.comp e) (by
      rw [← move_pt,he,map_zero,map_nsmul,ha,smul_zero])
    have hiy : ∀ t, y t - e t ∈ I := by
      rw [← coord_mod j hc,hy,map_nsmul,(coord_mod j hc I f e).mpr hf,he,map_zero,smul_zero]
    rw [succ_nsmul,← hy] at hz
    have hh := add_coord j I J hi h e y f z he hiy hf hz r
    rw [succ_nsmul]
    convert J.add_mem hh (ih y hy) using 1
    abel

end CuspDisk.Points
