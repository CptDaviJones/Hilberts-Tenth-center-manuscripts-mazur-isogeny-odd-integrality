import MazurOdd.PointLin
import MazurOdd.Depth

/-! Logarithmic velocity via dual numbers. The difference is taken using
the actual group law. Its coordinate in the tangent space is additive. -/
noncomputable section
namespace CuspDisk.Points
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open GoodReductionJacobian.RelativeGroupLaw
variable {G : Scheme.{0}} {g : G ⟶ Spec (CommRingCat.of ℤ)}
  {L : RelativeGroupLaw ℤ g} {hc : L.IsCommutative}
variable {R A B D : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing D]

variable (j : Spec (CommRingCat.of R) ⟶ G) [IsOpenImmersion j]
open CuspDisk.Shrink PowerSeries TrivSqZeroExt
variable {p : ℕ} [Fact p.Prime] {q : ℤ_[p]}

abbrev Pts (hc : L.IsCommutative) (T : Type) [CommRing T] := L.AlgPoints hc T
abbrev inc (A : Type) [CommRing A] := inlHom A A
def velocity : Pts hc (PS p) →+ Pts hc (DualNumber (PS p)) :=
  move (hc := hc) (jet (p := p)) - move (hc := hc) (inc (PS p))

theorem velocity_fst (x : Pts hc (PS p)) :
    move (baseDual (PS p)) (velocity x) = 0 := by
  rw [velocity,AddMonoidHom.sub_apply,map_sub,← move_comp,← move_comp]
  exact sub_eq_zero.mpr rfl

theorem velocity_coord (e : R →+* ℤ_[p]) (he : pt j hc e = 0)
    (x : Pts hc (PS p)) :
    ∃ v : R →+* DualNumber (PS p), pt j hc v = velocity x := by
  apply lift_of_map j (baseDual (PS p)) _ (PowerSeries.C.comp e)
  rw [← move_pt,he,map_zero]
  exact velocity_fst x

theorem velocity_multiple (e : R →+* ℤ_[p]) (he : pt j hc e = 0)
    (x : Pts hc (PS p)) (v : R →+* DualNumber (PS p))
    (hv : pt j hc v = velocity x) (m : ℕ) (u : R →+* DualNumber (PS p))
    (hu : pt j hc u = velocity (m • x)) (r : R) :
    (u r).snd = m • (v r).snd := by
  let d := baseDual (PS p)
  let b := (inc (PS p)).comp (PowerSeries.C.comp e)
  have hb : pt j hc b = 0 := by rw [← move_pt,← move_pt,he,map_zero,map_zero]
  have h0 : move d (pt j hc v) = 0 := hv ▸ velocity_fst x
  have ha : d.comp v = d.comp b := by
    apply inj j (hc := hc)
    rw [← move_pt,← move_pt,h0,hb,map_zero]
  have hd : ∀ t, v t - b t ∈ RingHom.ker d := by
    intro t
    rw [RingHom.mem_ker,map_sub,sub_eq_zero]
    exact DFunLike.congr_fun ha t
  have hl := nsmul_coord j d (RingHom.ker d) ⊥ (RingHom.ker_ne_top d)
    baseDual_square b v hb hd h0 m u (by rw [hu,map_nsmul,hv]) r
  have hh := congrArg (TrivSqZeroExt.sndHom (PS p) (PS p)) (sub_eq_zero.mp (Ideal.mem_bot.mp hl))
  rw [map_sub,map_nsmul,map_sub] at hh
  change (u r).snd - 0 = m • ((v r).snd - 0) at hh
  rwa [sub_zero,sub_zero] at hh

theorem velocity_error (e : R →+* ℤ_[p]) (he : pt j hc e = 0)
    (f : R →+* PS p) (v : R →+* DualNumber (PS p))
    (hv : pt j hc v = velocity (hc := hc) (p := p) (pt j hc f)) (k : ℕ) (hk : 0 < k)
    (h : ∀ r, W k (f r - PowerSeries.C (e r))) (r : R) :
    W (k+k) (euler (f r) - (v r).snd) := by
  let b := (inc (PS p)).comp (PowerSeries.C.comp e)
  let a := (inc (PS p)).comp f
  let z := (jet (p := p)).comp f
  let I := expandDual (depth p k)
  have hb : pt j hc b = 0 := by rw [← move_pt,← move_pt,he,map_zero,map_zero]
  have ha : ∀ t, a t - b t ∈ I := by
    intro t
    refine ⟨h t,?_⟩
    change 0 - (0 : PS p) ∈ depth p k
    simp
  have hz : ∀ t, z t - b t ∈ I := fun t => jet_sub k _ _ (h t)
  have hza : pt j hc z = pt j hc a + pt j hc v := by
    unfold z a
    rw [← move_pt,← move_pt,hv,velocity,AddMonoidHom.sub_apply,add_sub_cancel]
  have hi : ∀ t, v t - b t ∈ I := by
    rw [← coord_mod j hc,← sub_eq_iff_eq_add'.mpr hza,map_sub,
      (coord_mod j hc I z b).mpr hz,(coord_mod j hc I a b).mpr ha,hb,map_zero,sub_zero]
  have hh := (add_coord j I _ (dual_ne _ (depth_ne hk))
    (dual_mul _ _ (depth_mul p k k)) b a v z hb ha hi hza r).2
  change W (k+k) (euler (f r) - (0 + (v r).snd - 0)) at hh
  rwa [zero_add,sub_zero] at hh

end CuspDisk.Points
