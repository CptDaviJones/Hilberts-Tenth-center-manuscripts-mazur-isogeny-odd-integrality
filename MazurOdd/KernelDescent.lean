import MazurOdd.PoleDescent
import MazurOdd.ActualPoleCore

/-! The arithmetic conclusion directly on the input curve, at every odd prime.
A candidate pole records both j-coordinates, with the larger pole second.
TwoCusps assembles the logarithmic detector and the descent argument. -/

namespace MazurDescent
open AlgebraicCurve ModularCurve StablePlace WeierstrassCurve Affine FLTAudit.Uniform
open scoped Classical
noncomputable section

structure Background (N : ℕ) [NeZero N] : Prop where
  degree : (cuspInftyBar N).deg = 1
  commute : HeckeOperatorsCommuteBar N
  finite : EisensteinQuotientInvariantsFiniteAt N (heckeModuleBar N)
  special : MazurQuotientSpecialization N (heckeModuleBar N)
  nonzero : cuspidalClass N ≠ 0
  ideal : letI := heckeModuleBar N
          ∀ i ∈ eisensteinIdeal N, i • cuspidalClass N = 0

structure Moduli : Prop where
  smooth : SmoothVelu
  root : RootVelu
  symm : SymmetricData
  lift : LiftRoot
  unique : UniqueLift

variable {N ℓ : ℕ} [NeZero N]

def Matches (P : Pole N ℓ) (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (Q : (E.toAffine.baseChange L).Point) : Prop :=
  (P.a = algebraMap ℚ L E.j ∧ P.b = quotientJ E Q) ∨
  (P.a = quotientJ E Q ∧ P.b = algebraMap ℚ L E.j)

def Acts (B : Background N) (t : HeckeAlg) : Prop :=
  eisensteinEval N t = 1 ∧ heckeEvalBar B.commute t ≠ 0 ∧
  heckeEvalBar B.commute t (cuspidalClass N) = cuspidalClass N

def Conclusion (B : Background N) (P : Pole N ℓ) : Prop :=
  0 < Pole.exponent N ℓ ∧
  Pole.exponent N ℓ • eisensteinQuotientMk N (heckeModuleBar N) (P.D B.degree) = 0 ∧
  ∃ t : HeckeAlg, Acts B t ∧ Pole.exponent N ℓ • heckeEvalBar B.commute t (P.D B.degree) = 0

theorem from_kernel (H : Moduli) (B : Background N)
    (hp : N.Prime) (hp2 : N ≠ 2)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (Q : (E.toAffine.baseChange L).Point)
    (ho : addOrderOf Q = N)
    (hs : ∀ σ : L ≃ₐ[ℚ] L, ∃ k : ℕ, Point.map (W' := E.toAffine) σ.toAlgHom Q = k • Q)
    (hl : ℓ.Prime) (hodd : 2 < ℓ) (hd : ℓ ∣ E.j.den) :
    ∃ P : Pole N ℓ, Matches P E Q ∧ Conclusion B P := by
  obtain ⟨V,a,b,x,hV,hpair,ha,hb,hx,hfix,hj,hjp⟩ :=
    actual_pole_of H.smooth H.root H.symm H.lift H.unique N hp hp2 E Q ho hs ℓ hl hd
  let P : Pole N ℓ := ⟨V,hV,x,hx,hfix,a,b,hj,hjp,ha,hb⟩
  obtain ⟨hm,hk,t,ht,hne,hc,htD⟩ :=
    P.descend B.degree hl hodd B.commute B.finite (fun _ => B.special) B.nonzero B.ideal
  exact ⟨P,hpair,hm,hk,t,⟨ht,hne,hc⟩,htD⟩

/-- Only the normalized operators fixing the actual cusp difference need detection.
No exclusion of the level prime occurs in this interface. -/
def LocalInput (N : ℕ) [NeZero N] (B : Background N) : Prop :=
  letI := heckeModuleBar N
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], 2 < ℓ → ∀ (P : Pole N ℓ) (t : HeckeAlg), Acts B t →
    Nonempty (Expansion N ℓ (P.D B.degree) t)

theorem exclude (B : Background N) (geo : LocalInput N B)
    (hl : ℓ.Prime) (hodd : 2 < ℓ) (P : Pole N ℓ) (h : Conclusion B P) : False := by
  let : Fact ℓ.Prime := ⟨hl⟩
  let := heckeModuleBar N
  obtain ⟨hm,_,t,ht,htD⟩ := h
  rw [← heckeModuleBar_smul_def B.commute] at htD
  exact no_torsion hodd (geo ℓ hodd P t ht).some
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_,hm,htD⟩)

def Frozen : Prop := by
  classical
  exact ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], let L := AlgebraicClosure ℚ; ∀ Q : (E.toAffine.baseChange L).Point, (addOrderOf Q).Prime → (addOrderOf Q = 11 ∨ 17 ≤ addOrderOf Q) → (∀ σ : L ≃ₐ[ℚ] L, ∃ k : ℕ, WeierstrassCurve.Affine.Point.map (W' := E.toAffine) σ.toAlgHom Q = k • Q) → ∀ p : ℕ, p.Prime → 2 < p → ¬ p ∣ E.j.den

theorem frozen_of_local (H : Moduli)
    (arith : ∀ (p : ℕ) [Fact p.Prime], p = 11 ∨ 17 ≤ p → Background p)
    (geo : ∀ (p : ℕ) [Fact p.Prime] (h : p = 11 ∨ 17 ≤ p),
      LocalInput p (arith p h)) : Frozen := by
  intro E hE K Q hp hn hs ℓ hl ho hd
  let : Fact (addOrderOf Q).Prime := ⟨hp⟩
  obtain ⟨P,_,h⟩ := from_kernel H (arith _ hn) hp (by omega) E Q rfl hs hl ho hd
  exact exclude _ (geo _ hn) hl ho P h

end
end MazurDescent
