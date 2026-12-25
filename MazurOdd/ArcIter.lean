import MazurOdd.PointLin
import MazurOdd.Depth
import MazurOdd.Primitive
/-! Multiples of an integral formal arc based at the unit. -/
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

theorem iterates_at (e : R →+* ℤ_[p]) (he : pt j hc e = 0) (f : R →+* PS p)
    (h0 : move (PowerSeries.constantCoeff (R := ℤ_[p])) (pt j hc f) = 0) (k : ℕ) :
    ∃ b : R →+* PS p, pt j hc b = p^k • pt j hc f ∧
      ∀ t, W (k+1) (b t - PowerSeries.C (e t)) := by
  induction k with
  | zero =>
    refine ⟨f,by rw [pow_zero,one_smul],?_⟩
    rw [move_pt,← he] at h0
    intro t
    apply wt1
    rw [map_sub,constantCoeff_C,sub_eq_zero]
    exact DFunLike.congr_fun (inj j h0) t
  | succ k ih =>
    obtain ⟨b,hb,h⟩ := ih
    have hbase : move (PowerSeries.constantCoeff (R := ℤ_[p])) (pt j hc b) = 0 := by
      rw [hb,map_nsmul,h0,smul_zero]
    obtain ⟨z,hz⟩ := lift_of_map j (PowerSeries.constantCoeff (R := ℤ_[p]))
      (p • pt j hc b) e (by rw [map_nsmul,hbase,he,smul_zero])
    refine ⟨z,by rw [hz,hb,← mul_smul,pow_succ'],?_⟩
    intro t
    have hs : pt j hc (PowerSeries.C.comp e) = 0 := by rw [← move_pt,he,map_zero]
    have hi := nsmul_coord j (PowerSeries.constantCoeff (R := ℤ_[p]))
      (depth p (k+1)) (depth p (k+1+(k+1))) (depth_ne (Nat.succ_pos k)) (depth_mul _ _ _)
      _ b hs h hbase p z hz t
    rw [nsmul_eq_mul] at hi
    have hh := W.mono (k := k+1+(k+1)) (j := k+1+1) hi (by omega)
    have hm := hh.add (h t).pmul
    change W _ (z t - PowerSeries.C (e t) - (p : PS p) * (b t - PowerSeries.C (e t)) +
       (p : PS p) * (b t - PowerSeries.C (e t))) at hm
    rwa [sub_add_cancel] at hm

theorem primitive_exact_loop (hq : ‖q‖ < 1) (e : R →+* ℤ_[p]) (he : pt j hc e = 0)
    (f : R →+* PS p)
    (h0 : move (PowerSeries.constantCoeff (R := ℤ_[p])) (pt j hc f) = 0)
    (h1 : move (atQ hq).toRingHom (pt j hc f) = 0) (r : R) :
    primitive hq (euler (f r)) = 0 := by
  rw [move_pt,← he] at h0 h1
  have ha : constantCoeff (f r) = e r := DFunLike.congr_fun (inj j h0) r
  have hb : atQ hq (f r) = e r := DFunLike.congr_fun (inj j h1) r
  have h := primitive_euler hq (f r - PowerSeries.C (e r))
    (by rw [map_sub,constantCoeff_C,ha,sub_self])
  have ht : atQ hq (PowerSeries.C (e r)) = e r := (atQ hq).commutes (e r)
  simpa only [euler,map_sub,derivative_C,sub_zero,hb,ht,sub_self,PadicInt.coe_zero] using h

end CuspDisk.Points
