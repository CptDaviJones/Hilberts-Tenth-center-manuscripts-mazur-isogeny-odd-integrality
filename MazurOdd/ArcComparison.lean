import MazurOdd.DiskBridge
import MazurOdd.NeronAction
import MazurOdd.PointChart
/-! The two geometric constructions needed by the local-integral route.
Here the comparisons are at the actual endpoint over an extension field,
and on the level of formal coefficients, never on the values of integrals. -/
noncomputable section
namespace CuspDisk.Neron
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open GoodReductionJacobian.RelativeGroupLaw
open ModularCurve AlgebraicCurve NeronModelInfra CuspDisk.Points CuspDisk.Shrink
open scoped Classical
variable {N p : ℕ} [Fact N.Prime] [Fact p.Prime] {q : ℤ_[p]}
variable {A B : Type} [CommRing A] [CommRing B]
variable {M : JZeroNeronIdentityComponent N}
open MazurDescent
variable {K : Type} [Field K] [Algebra ℚ_[p] K] {P : Pole N p}

def incZ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra ℚ_[p] K] :
    ℤ_[p] →+* K := (algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])

theorem incZ_injective (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra ℚ_[p] K] :
    Function.Injective (incZ p K) :=
  (algebraMap ℚ_[p] K).injective.comp (fun _ _ h => Subtype.ext h)

structure Arc (M : JZeroNeronIdentityComponent N) (K : Type) [Field K]
    [Algebra ℚ_[p] K] {P : Pole N p} (z : Parameter P) where
  ι : Qbar →+* K
  x : Pts M.comm (PS p)
  origin : move (PowerSeries.constantCoeff (R := ℤ_[p])) x = 0
  at_point : move (incZ p K) (move (atQ z.small).toRingHom x) =
    move ι (rational M (P.D (deg_cuspInftyBar N)))

def coeffAt (ι : Qbar →+* K) (w : Omega N) (n : ℕ) : K :=
  ι ((diffQExpBar N w).coeff (n : ℤ))

theorem coeffAt_omega (ι : Qbar →+* K) (f : Lat N) :
    coeffAt ι (omega N f) = liftCoeff p K (series p f) := by
  funext n
  simp only [coeffAt,omega_coeff,liftCoeff,series,PowerSeries.coeff_mk,
    PadicInt.coe_intCast,map_intCast]

variable {z : Parameter P}
def velocities (K : Type) [Field K] [Algebra ℚ_[p] K]
    (C : Chart M.comm p) (x : Pts M.comm (PS p)) : Submodule K (ℕ → K) :=
  Submodule.span K (Set.range fun r => liftCoeff p K (C.coordinates x r).snd)

/-- This condition concerns just algebraic differentials and coefficients.
There is no vanishing, non-torsion or local integral in its definition. -/
def Comparison (a : Arc M K z) : Prop :=
  ∀ t : HeckeAlg, ∃ (T : Operator M t) (C : Chart M.comm p) (U : EndΩ N),
    Paired N (heckeEvalBar (heckeOperatorsCommuteBar N) t) U ∧
    (∀ f : Lat N, U (omega N f) = omega N (t • f)) ∧
    ∀ w ∈ regularDifferentialsBar N,
      coeffAt a.ι (U w) ∈ velocities (M := M) K C (T.action a.x)

theorem integral_vanishes (a : Arc M K z) (cmp : Comparison a)
    (t : HeckeAlg) (ht : IsOfFinAddOrder
      (heckeEvalBar (heckeOperatorsCommuteBar N) t (P.D (deg_cuspInftyBar N)))) (f : Lat N) :
    primitive z.small (series p (t • f)) = 0 := by
  obtain ⟨T,C,U,_,hU,h⟩ := cmp t
  have hh := h _ (regular f)
  rw [hU,coeffAt_omega (p := p)] at hh
  have hz : move (PowerSeries.constantCoeff (R := ℤ_[p])) (T.action a.x) = 0 := by
    rw [T.natural,a.origin,map_zero]
  exact integral_of_span C.j z.small C.e C.unit (T.action a.x) hz
    (incZ p K) (incZ_injective p K) (T.torsion z.small _ _ _ _ a.at_point ht)
    _ (C.coordinates_eq _) _ hh

theorem exclude (a : Arc M K z) (cmp : Comparison a) (ho : 2 < p)
    (t : HeckeAlg) (ht : IsOfFinAddOrder
      (heckeEvalBar (heckeOperatorsCommuteBar N) t (P.D (deg_cuspInftyBar N))))
    (hd : ∃ f : Lat N, ∃ n : ℕ, 0 < n ∧ aZ (t • f) n ≠ 0) : False := by
  obtain ⟨f,hf⟩ := FLTAudit.CuspLog.one_nonzero_primitive aZ (step_actual N) t ho
    (show ‖(z.x : ℚ_[p])‖ < 1 from z.small) (PadicInt.coe_ne_zero.mpr z.nz) hd
  have he := scaled_eval z.small 1 (t • f)
  rw [map_one,_root_.one_mul,PadicInt.coe_one,_root_.one_mul,integral_vanishes a cmp t ht f] at he
  exact hf he.symm

def Realised {N p : ℕ} [Fact N.Prime] [Fact p.Prime] {P : Pole N p} (z : Parameter P) : Prop :=
  ∃ (M : JZeroNeronIdentityComponent N) (K : Type) (_ : Field K) (_ : Algebra ℚ_[p] K)
    (a : Arc M K z), Comparison a

end CuspDisk.Neron
