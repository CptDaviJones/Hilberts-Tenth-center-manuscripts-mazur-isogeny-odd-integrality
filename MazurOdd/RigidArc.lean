import MazurOdd.PrimeOrbit
/-! Detect a non-constant arc by a Hecke translate with nonzero integral.
The trace comparison is needed only for the chosen generic point. -/
noncomputable section
namespace CuspDisk.Generic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open ModularCurve AlgebraicCurve StablePlace CuspDisk.Infinity CuspDisk.Shrink
open CuspDisk.Points CuspDisk.Neron PowerSeries TrivSqZeroExt
open scoped KaehlerDifferential Classical
variable {N p : ℕ} [Fact N.Prime] [Fact p.Prime] {K : Type} [Field K]
variable [Algebra ℚ_[p] K] [Algebra L K]
variable {J : JZeroNeronIdentityComponent N}

open CuspDisk.Steps FLTAudit.CuspLog
variable {F : Family J} {q : ℤ_[p]}

theorem word_integral (hq : ‖q‖ < 1) (s : Test J p)
    (w : List Nat.Primes) (x : Pts J.comm (PS p)) (y : Y J)
    (h : Agrees K x y) (hy : Sync (algebraMap L K) F p y)
    (h0 : move (PowerSeries.constantCoeff (R := ℤ_[p])) x = 0)
    (ht : IsOfFinAddOrder (move (atQ hq).toRingHom x)) :
    (∑' n : ℕ, primeWord N w (seqOf x s) n * (q : ℚ_[p])^n / (n : ℚ_[p])) = 0 := by
  induction w generalizing x y with
  | nil =>
    have he := point_torsion s.1.j hq s.1.e s.1.unit x h0 ht _ (s.1.coordinates_eq _) s.2
    rw [primitive_eq] at he
    exact he
  | cons r w ih =>
    change (∑' n : ℕ, primeWord N w (primeStep N r.val (seqOf x s)) n *
      (q : ℚ_[p])^n / (n : ℚ_[p])) = 0
    rw [← prime_seq h hy s r]
    apply ih _ _ (agree_op h (F r)) (hy.act r)
    · rw [(F r).natural,h0,map_zero]
    · rw [(F r).natural]
      obtain ⟨m,hm,hz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
      exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m,hm,by rw [← map_nsmul,hz,map_zero]⟩

theorem rigid_arc (ho : 2 < p) (hq : ‖q‖ < 1) (hn : q ≠ 0)
    (x : Pts J.comm (PS p)) (y : Y J)
    (h : Agrees K x y) (hy : Sync (algebraMap L K) F p y)
    (h0 : move (PowerSeries.constantCoeff (R := ℤ_[p])) x = 0)
    (ht : IsOfFinAddOrder (move (atQ hq).toRingHom x)) :
    x = 0 := by
  by_contra hx
  obtain ⟨C⟩ := chart_exists J.comm p
  obtain ⟨r,n,hp,hnz⟩ := velocity_nonzero C x h0 hx
  let s : Test J p := ⟨C,r⟩
  have hb : ∃ B : ℝ, ∀ n : ℕ, 0 < n → ‖seqOf x s n‖ ≤ B :=
    ⟨1,fun k _ => PadicInt.norm_le_one _⟩
  obtain ⟨w,hw⟩ := exists_primeWord_tsum_ne_zero N ho
    (show ‖(q : ℚ_[p])‖ < 1 from hq) (PadicInt.coe_ne_zero.mpr hn)
    hb ⟨n,hp,PadicInt.coe_ne_zero.mpr hnz⟩
  exact hw (word_integral hq s w x y h hy h0 ht)

theorem rigid_generic (ho : 2 < p) (hq : ‖q‖ < 1) (hn : q ≠ 0)
    (x : Pts J.comm (PS p)) (y : Y J)
    (h : Agrees K x y) (hy : Sync (algebraMap L K) F p y)
    (h0 : move (PowerSeries.constantCoeff (R := ℤ_[p])) x = 0)
    (ht : IsOfFinAddOrder (move (scalar p K) (move (atQ hq).toRingHom x))) :
    y = 0 := by
  obtain ⟨C⟩ := chart_exists J.comm p
  have ht' := torsion_over C.j hq C.e C.unit x h0 _ (scalar_inj p K) ht
  have he := rigid_arc ho hq hn x y h hy h0 ht'
  apply point_inj J (ιM K N) (ιM K N).injective
  unfold Agrees at h
  rw [← h,he,map_zero,map_zero]

end CuspDisk.Generic
