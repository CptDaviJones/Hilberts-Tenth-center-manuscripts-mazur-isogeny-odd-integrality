import MazurOdd.CoeffSteps
import MazurOdd.IntegralCriterion
import MazurOdd.VelocityDetect
/-! It is enough to compare the positive q-expansion coefficients for
prime correspondences on the original generic point. This property is
preserved by arbitrary words and integer linear combinations. -/
noncomputable section
namespace CuspDisk.Generic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open ModularCurve AlgebraicCurve StablePlace CuspDisk.Infinity CuspDisk.Shrink
open CuspDisk.Points CuspDisk.Neron PowerSeries TrivSqZeroExt
open scoped KaehlerDifferential Classical
variable {N p : ℕ} [Fact N.Prime] [Fact p.Prime] {K : Type} [Field K]
variable {J : JZeroNeronIdentityComponent N}

open CuspDisk.Steps FLTAudit.CuspLog

abbrev Family (J : JZeroNeronIdentityComponent N) :=
  ∀ r : Nat.Primes, Operator J (heckeGen r)
variable (i : L →+* K) (F : Family J)

def read (s : Test J p) : Y J →+ (ℕ → K) :=
  AddMonoidHom.mk' (fun y => coeffAt i (covector s y))
    (fun x y => by funext n; simp [coeffAt])

def Sync (i : L →+* K) (F : Family J) (p : ℕ) [Fact p.Prime] (y : Y J) : Prop :=
  ∀ (r : Nat.Primes) (s : Test J p),
    read i s ((F r).action y) = step N r (read i s y)

theorem sync_of_traces (y : Y J) (h : Traces p y) :
    ∃ F : Family J, Sync i F p y := by
  choose T hT using h
  refine ⟨T,?_⟩
  intro r s
  change coeffAt i (covector s ((T r).action y)) = step N r (coeffAt i (covector s y))
  rw [hT r s]
  exact coeff_step r (covector s y) i

variable {i F}
theorem Sync.add {x y : Y J} (hx : Sync i F p x) (hy : Sync i F p y) : Sync i F p (x+y) := by
  intro r s
  rw [map_add,map_add,map_add,map_add,hx r s,hy r s]

theorem Sync.int {y : Y J} (hy : Sync i F p y) (m : ℤ) : Sync i F p (m • y) := by
  intro r s
  rw [map_zsmul,map_zsmul,map_zsmul,map_zsmul,hy r s]

theorem Sync.act {y : Y J} (hy : Sync i F p y) (u : Nat.Primes) :
    Sync i F p ((F u).action y) := by
  intro r s
  obtain ⟨t,ht⟩ := test_comp (F r) s
  have he (z : Y J) : read i s ((F r).action z) = read i t z :=
    congrArg (coeffAt i) (DFunLike.congr_fun ht z)
  rw [he,hy u,← he,hy r,hy u,commute]

def seqOf (x : Pts J.comm (PS p)) (s : Test J p) (n : ℕ) : ℚ_[p] :=
  (PowerSeries.coeff n (signals x s) : ℤ_[p])

variable [Algebra ℚ_[p] K] [Algebra L K]
theorem read_seq {x : Pts J.comm (PS p)} {y : Y J} (h : Agrees K x y)
    (s : Test J p) :
    read (algebraMap L K) s y = fun n => algebraMap ℚ_[p] K (seqOf x s n) :=
  agree_coefficient x y h s.1 _ (coord_pt _ _) s.2

theorem agree_op {x : Pts J.comm (PS p)} {y : Y J} (h : Agrees K x y)
    {t : HeckeAlg} (T : Operator J t) : Agrees K (T.action x) (T.action y) := by
  unfold Agrees at *
  rw [T.natural,T.natural,h]

theorem prime_seq {x : Pts J.comm (PS p)} {y : Y J} (h : Agrees K x y)
    (hy : Sync (algebraMap L K) F p y) (s : Test J p) (r : Nat.Primes) :
    seqOf ((F r).action x) s = primeStep N r.val (seqOf x s) := by
  have e := hy r s
  rw [read_seq (agree_op h (F r)),read_seq h] at e
  funext n
  apply (algebraMap ℚ_[p] K).injective
  have hh := congrFun e n
  simp only [primeStep,step,up,down,AddMonoidHom.add_apply,AddMonoidHom.mk'_apply,Pi.add_apply] at hh ⊢
  split_ifs at hh ⊢ <;> simpa only [map_add,map_mul,map_natCast,map_zero] using hh

end CuspDisk.Generic
