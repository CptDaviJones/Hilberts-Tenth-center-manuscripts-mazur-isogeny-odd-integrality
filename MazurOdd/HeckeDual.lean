import MazurOdd.LatDiff

/-! A matched pair of actions. A composition of divisor operators is paired
with the reversed composition on differentials. No commutation of arbitrary
operators on the space of meromorphic differentials is assumed. -/
namespace CuspDisk
noncomputable section
open ModularCurve AlgebraicCurve
open scoped KaehlerDifferential Classical
abbrev EndJ (N : ℕ) [NeZero N] := Module.End ℤ (JZero N)
abbrev EndΩ (N : ℕ) [NeZero N] := Module.End Qbar (Omega N)

inductive Paired (N : ℕ) [NeZero N] : EndJ N → EndΩ N → Prop where
  | scalar (m : ℤ) : Paired N (m : EndJ N) (m : EndΩ N)
  | gen (r : Nat.Primes) : Paired N (heckeOperatorBar N r) (heckeDiffBar N r)
  | add {A B : EndJ N} {U V : EndΩ N} :
      Paired N A U → Paired N B V → Paired N (A+B) (U+V)
  | comp {A B : EndJ N} {U V : EndΩ N} :
      Paired N A U → Paired N B V → Paired N (A*B) (V*U)

variable {N : ℕ} [NeZero N]

theorem matched (hc : HeckeOperatorsCommuteBar N) (t : HeckeAlg) :
    ∃ U : EndΩ N, Paired N (heckeEvalBar hc t) U ∧
      ∀ f : Lat N, U (omega N f) = omega N (t • f) := by
  induction t using MvPolynomial.induction_on with
  | C m =>
    rw [heckeEvalBar_C]
    refine ⟨(m : EndΩ N), Paired.scalar m, ?_⟩
    intro f
    have e : (MvPolynomial.C m : HeckeAlg) = (m : HeckeAlg) := by
      rw [← MvPolynomial.algebraMap_eq,eq_intCast]
    rw [e,Int.cast_smul_eq_zsmul,map_zsmul]
    rw [← zsmul_one, LinearMap.smul_apply,Module.End.one_apply]
  | add t s ht hs =>
    obtain ⟨U,hU,eU⟩ := ht
    obtain ⟨V,hV,eV⟩ := hs
    rw [map_add]
    refine ⟨U+V,Paired.add hU hV,?_⟩
    intro f
    rw [add_smul,map_add,LinearMap.add_apply,eU,eV]
  | mul_X t r ht =>
    obtain ⟨U,hU,eU⟩ := ht
    change ∃ V : EndΩ N, Paired N (heckeEvalBar hc (t * heckeGen r)) V ∧ _
    rw [map_mul,heckeEvalBar_heckeGen]
    refine ⟨heckeDiffBar N r * U, Paired.comp hU (.gen r),?_⟩
    intro f
    rw [Module.End.mul_apply,eU,omega_gen,← mul_smul,mul_comm]
    rfl

theorem matched_coeff (hc : HeckeOperatorsCommuteBar N) (t : HeckeAlg) :
    ∃ U : EndΩ N, Paired N (heckeEvalBar hc t) U ∧
      ∀ f : Lat N, diffQExpBar N (U (omega N f)) =
        HahnSeries.ofPowerSeries ℤ Qbar (PowerSeries.mk fun n => (aZ (t • f) n : Qbar)) := by
  obtain ⟨U,hU,e⟩ := matched hc t
  exact ⟨U,hU, fun f => by rw [e,omega_series]⟩

end
end CuspDisk
