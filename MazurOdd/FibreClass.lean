import MazurOdd.FibreSum
import MazurOdd.FibreDistinct
/-! Compute the action in Picard degree zero on an ordinary unramified
fibre. The degree correction at the base cusp is kept explicit. -/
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


def proj₀ (N : ℕ) [Fact N.Prime] :
    Divisor L (M N) →+ Divisor.degZero (K := L) (F := M N) :=
  AddMonoidHom.mk' (fun D => ⟨D - Divisor.degree D • Finsupp.single (cuspInftyBar N) 1,
    Divisor.mem_degZero.mpr (by rw [map_sub,map_zsmul,Divisor.degree_single,deg_cuspInftyBar]; simp)⟩) (by
      intro A B
      apply Subtype.ext
      change A+B - Divisor.degree (A+B) • Finsupp.single (cuspInftyBar N) 1 =
        A - Divisor.degree A • Finsupp.single (cuspInftyBar N) 1 +
        (B - Divisor.degree B • Finsupp.single (cuspInftyBar N) 1)
      rw [map_add,add_smul]
      abel)

def project (N : ℕ) [Fact N.Prime] : Divisor L (M N) →+ JZero N :=
  AddMonoidHom.mk' (fun D => Pic0.mk (proj₀ N D)) fun D E => by rw [map_add,Pic0.mk_add]

theorem project_zero (D : Divisor.degZero (K := L) (F := M N)) :
    project N (D : Divisor L (M N)) = Pic0.mk D := by
  apply congrArg Pic0.mk
  apply Subtype.ext
  change (D : Divisor L (M N)) - Divisor.degree (D : Divisor L (M N)) •
    Finsupp.single (cuspInftyBar N) 1 = D.val
  rw [Divisor.mem_degZero.mp D.property,zero_smul,sub_zero]

theorem project_single (v : Pt N) : project N (Finsupp.single v 1) = aj v := by
  apply congrArg Pic0.mk
  apply Subtype.ext
  change Finsupp.single v (1 : ℤ) - Divisor.degree (Finsupp.single v 1) •
    Finsupp.single (cuspInftyBar N) 1 =
    Finsupp.single v (1 : ℤ) - Finsupp.single (cuspInftyBar N) 1
  rw [Divisor.degree_single,degree_one,Nat.cast_one,mul_one,one_smul]

variable {n : ℕ} [NeZero n] [HasPrincipalDivisors L (M n)]
variable (a b : M N →ₐ[L] M n) (ha : a.toRingHom.IsIntegral) (hb : b.toRingHom.IsIntegral)
variable (hf : FiniteAlong L a) (hI : FundamentalIdentityAlong L b hb) (hN : NormFormulaAlong L a hf)

def correction : JZero N :=
  -(project N (Divisor.correspondence b a hb ha (Finsupp.single (cuspInftyBar N) 1)))

theorem picard_point (v : Pt N) :
    Pic0.correspondence b a hb ha hI hf hN (aj v) =
      project N (Divisor.correspondence b a hb ha (Finsupp.single v 1)) + correction a b ha hb := by
  unfold aj MazurDescent.difference
  rw [Pic0.correspondence_mk,← project_zero,Pic0.coe_degZeroCorrespondence]
  change project N (Divisor.correspondence b a hb ha
    (Finsupp.single v 1 - Finsupp.single (cuspInftyBar N) 1)) = _
  rw [map_sub,map_sub,sub_eq_add_neg]
  rfl

theorem picard_sum {ι : Type} (v : Pt N) (S : Finset ι) (W : ι → Pt n)
    (hc : S.card = finrankAlong L b) (hi : Set.InjOn W (S : Set _))
    (hr : ∀ i ∈ S, (W i).restrictAlong b hb = v) :
    Pic0.correspondence b a hb ha hI hf hN (aj v) =
      (∑ i ∈ S, aj ((W i).restrictAlong a ha)) + correction a b ha hb := by
  let : IsCurveOver L (M N) := isCurveOver_modularFunctionFieldBar N
  rw [picard_point,Divisor.correspondence_apply,fibre_sum b hb hI v S W hc hi hr,map_sum,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Divisor.pushforwardAlong_single_one_of_isAlgClosed a ha hf,project_single]

end Fibre
end CuspDisk.Generic
