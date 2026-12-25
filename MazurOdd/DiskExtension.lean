import MazurOdd.OriginLift
/-! Reduction to extending one generic point over the integral formal
disk. No choice of embedding of the constants, endpoint, trace,
differential or logarithm remains in the hypothesis. -/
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

variable {P : Pole N p}

theorem point_fixed [CharZero K] (i j : L →+* K)
    (J : JZeroNeronIdentityComponent N) (P : Pole N p) :
    move i (rational J (P.D (deg_cuspInftyBar N))) =
      move j (rational J (P.D (deg_cuspInftyBar N))) := by
  let : Algebra L K := j.toAlgebra
  have : IsScalarTower ℚ L K := IsScalarTower.of_algebraMap_eq fun t => by
    change algebraMap ℚ K t = j (algebraMap ℚ L t)
    simp
  let u := i.toRatAlgHom
  let σ : L ≃ₐ[ℚ] L := AlgEquiv.ofBijective (u.restrictNormal L)
    (Algebra.IsAlgebraic.algHom_bijective _)
  have he : j.comp (σ : L →+* L) = i := RingHom.ext fun x => u.restrictNormal_commutes L x
  let D := P.D (deg_cuspInftyBar N)
  have hg : move (σ : L →+* L) (rational J D) = rational J D := by
    have hh := J.pts_galois σ D
    rw [show σ • D = D from P.fixed_D _ σ] at hh
    exact RelativeGroupLaw.AlgPoints.ext (Subtype.ext hh.symm)
  rw [← he,move_comp,hg]

theorem at_parameter (K : Type) [Field K] [CharZero K] [Algebra ℚ_[p] K] [Algebra L K]
    (z : Parameter P) (x : Pts J.comm (PS p)) (y : Y J) (hy : Pin y)
    (h : move (sh K z.small) x = move (center K N z.small) y) :
    move (scalar p K) (move (atQ z.small).toRingHom x) =
      move (algebraMap L K) (rational J (P.D (deg_cuspInftyBar N))) := by
  obtain ⟨hv,_,hr⟩ := centered_at_point (K := K) z
  let u := (PowerSeries.map (scalar p K)).comp (translate z.small).toRingHom
  have he := reduce_at x y hy P.x u (center K N z.small) (algebraMap L K) h
    (fun f hf => (hv f).mp hf) hr
  have hu : PowerSeries.constantCoeff.comp u = (scalar p K).comp (atQ z.small).toRingHom := by
    rw [← translate_const]
    ext1 f
    unfold u
    simp only [RingHom.comp_apply,← coeff_zero_eq_constantCoeff,coeff_map]
  rw [hu,move_comp] at he
  exact he

theorem at_parameter' (K : Type) [Field K] [CharZero K] [Algebra ℚ_[p] K] [IsAlgClosed K]
    (z : Parameter P) (x : Pts J.comm (PS p)) (y : Y J) (hy : Pin y)
    (g : M N →+* World p) (hg : Compatible g) (he : move (incP p) x = move g y)
    (i : L →+* K) :
    move (scalar p K) (move (atQ z.small).toRingHom x) =
      move i (rational J (P.D (deg_cuspInftyBar N))) := by
  obtain ⟨e,he'⟩ := moved K z.small x y g hg he
  exact (at_parameter K z x y hy he').trans (point_fixed _ i J P)

theorem arc_of_extension (K : Type) [Field K] [CharZero K] [Algebra ℚ_[p] K] [IsAlgClosed K]
    (z : Parameter P) (y : Y J) (hy : Pin y) (hex : Extends p y) :
    ∃ (_ : Algebra L K) (a : Arc J K z), a.ι = algebraMap L K ∧ Agrees K a.x y := by
  obtain ⟨x,g,hg,he⟩ := hex
  have h0 : ‖(0 : ℤ_[p])‖ < 1 := by simp
  obtain ⟨e,h⟩ := moved K h0 x y g hg he
  rw [sh,translate_zero,at_origin] at h
  have hh : Agrees K x y := by
    have hi : (ιP K p).comp (AlgHom.id ℤ_[p] (PS p)).toRingHom = ιP K p := rfl
    rw [hi] at h
    exact h
  have hx := origin_from_generic x y hy hh
  have ht := at_parameter' K z x y hy g hg he (algebraMap L K)
  exact ⟨e,⟨algebraMap L K,x,hx,ht⟩,rfl,hh⟩

theorem no_pole_of_extension (hn : N = 11 ∨ 17 ≤ N) (ho : 2 < p)
    (P : Pole N p) (z : Parameter P) (y : Y J) (hy : Pin y) (hex : Extends p y) : False := by
  obtain ⟨_,a,ha,h⟩ := arc_of_extension (AlgebraicClosure ℚ_[p]) z y hy hex
  exact two_cusps hn ho a ha y h (hy.traces p) hy.zero

/-- IntegralConclusion supplies the disk extension criterion. -/
def DiskExtension : Prop :=
  ∀ (N p : ℕ) [Fact N.Prime] [Fact p.Prime],
    N = 11 ∨ 17 ≤ N → 2 < p →
      ∃ (J : JZeroNeronIdentityComponent N) (y : Y J), Pin y ∧ Extends p y

theorem from_extension (h : DiskExtension) : Frozen := by
  intro E hE K Q hp hn hs p hl ho hd
  let : Fact (addOrderOf Q).Prime := ⟨hp⟩
  let : Fact p.Prime := ⟨hl⟩
  obtain ⟨P,_,⟨z⟩⟩ := point_native hp (by omega) E Q rfl hs hd
  obtain ⟨_,y,hy,he⟩ := h _ _ hn ho
  exact no_pole_of_extension hn ho P z y hy he

theorem from_model_extension
    (h : ∀ (N p : ℕ) [Fact N.Prime] [Fact p.Prime],
      N = 11 ∨ 17 ≤ N → 2 < p → ∃ A : AJModel N, Extends p (genAJ A)) :
    Frozen := by
  apply from_extension
  intro N p _ _ hn ho
  obtain ⟨A,hA⟩ := h N p hn ho
  exact ⟨A.J,genAJ A,pinned A,hA⟩

end Fibre
end CuspDisk.Generic
