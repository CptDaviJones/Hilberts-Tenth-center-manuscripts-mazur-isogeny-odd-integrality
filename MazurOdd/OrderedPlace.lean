import MazurOdd.StablePlace
import MazurOdd.PoleDerivative
import MazurOdd.PrimeBranches

/-!
For the ordinary normalized shape of Φ at prime level, the larger pole
is automatically a simple root. Either ordering suffices for the actual
FLT specialization statement, which takes arbitrary j₁ and j₂. We choose
the order in which the first specialization branch is applicable.
-/
namespace StablePlace
open AlgebraicCurve ModularCurve WeierstrassCurve Affine PoleDerivative
open scoped Classical
noncomputable section

variable {p : ℕ} [NeZero p] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation L Γ)

/-- Exactly the formula of ModularCurve.PhiGen.EvalSymm, avoiding imports
of the analytic construction. Only evaluations at rational constants are used. -/
def SymmetricAt (K : Type*) [Field K] (data : ModularPolynomialData p) : Prop :=
  ∀ x y : K,
    data.Φ.eval₂ (Polynomial.aeval (R := ℤ) x).toRingHom y =
    data.Φ.eval₂ (Polynomial.aeval (R := ℤ) y).toRingHom x

def Symmetric (data : ModularPolynomialData p) : Prop :=
  ∀ x y : LaurentSeries ℚ,
    data.Φ.eval₂ (Polynomial.aeval (R := ℤ) x).toRingHom y =
    data.Φ.eval₂ (Polynomial.aeval (R := ℤ) y).toRingHom x

theorem symmetry_cast (data : ModularPolynomialData p) (h : Symmetric data) :
    SymmetricAt (LaurentSeries ℚ) data := by
  unfold Symmetric at h
  have eq : HahnSeries.powerSeriesAlgebra ℤ ℚ = Ring.toIntAlgebra (LaurentSeries ℚ) :=
    Subsingleton.elim _ _
  rw [eq] at h
  exact h

private theorem rat_compat (K : Type*) [Field K] [Algebra ℚ K]
    (N : ℕ) (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℤ) (x y : ℚ) :
    (shape N s c).eval₂ (Polynomial.aeval (R := ℤ) (algebraMap ℚ K x)).toRingHom
      (algebraMap ℚ K y) = algebraMap ℚ K
        ((shape N s c).eval₂ (Polynomial.aeval (R := ℤ) x).toRingHom y) := by
  rw [evaluate, evaluate]
  simp only [map_add, map_sub, map_mul, map_pow, map_sum, map_intCast]

/-- At rational input pairs the FLT Laurent series symmetry suffices. -/
theorem swap_rational (K : Type*) [Field K] [Algebra ℚ K] (data : ModularPolynomialData p)
    (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℤ)
    (hshape : data.Φ = shape p s c) (hsymm : SymmetricAt K data)
    (x y : ℚ) (hr : AtRoot data (algebraMap ℚ L x) (algebraMap ℚ L y)) :
    AtRoot data (algebraMap ℚ L y) (algebraMap ℚ L x) := by
  have e := hsymm (algebraMap ℚ K x) (algebraMap ℚ K y)
  rw [hshape] at e
  have he := (rat_compat K p s c x y).symm.trans
    (e.trans (rat_compat K p s c y x))
  have h := (algebraMap ℚ K).injective he
  unfold AtRoot at hr ⊢
  rw [hshape] at hr ⊢
  exact (rat_compat L p s c y x).trans ((congrArg (algebraMap ℚ L) h.symm).trans
    ((rat_compat L p s c x y).symm.trans hr))

/-- Order the pair by the sizes of its two poles, and return a simple
root in the second variable. This includes the case of residue characteristic p. -/
theorem choose_order (hp : p.Prime) (data : ModularPolynomialData p)
    (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℤ)
    (hshape : data.Φ = shape p s c)
    (hs : ∀ t ∈ s, t.1 ≤ p ∧ t.2 ≤ p ∧ (t.1 < p ∨ t.2 < p))
    (x y : L) (hx : 1 < v x) (hr : AtRoot data x y) (hr' : AtRoot data y x) :
    ∃ a b : L, ((a = x ∧ b = y) ∨ (a = y ∧ b = x)) ∧
      1 < v a ∧ v b = v a ^ p ∧ AtRoot data a b ∧ Simple data a b := by
  have simpRoot (a b : L) (ha : 1 < v a) (hv : v b = v a ^ p) (h : AtRoot data a b) :
      Simple data a b := by
    apply simple_of_derivative_ne data a b h
    have hab : v a ≤ v b := by
      rw [hv]
      simpa using pow_le_pow_right₀ ha.le hp.one_lt.le
    unfold AtRoot at h
    rw [hshape] at h ⊢
    exact derivative_ne v hp.one_lt a b ha hab s c hs h
  have hpoly := hr
  unfold AtRoot at hpoly
  erw [hshape,evaluate] at hpoly
  let d := fun t => -(c t : L)
  have hc : ∀ t ∈ s, v (d t) ≤ 1 := by
    intro t _
    unfold d
    rw [v.map_neg]
    exact integer_bound v (c t)
  have he : x^(p+1) + y^(p+1) = x^p * y^p + ∑ t ∈ s, d t * (x^t.1 * y^t.2) := by
    simp only [d, neg_mul, Finset.sum_neg_distrib]
    linear_combination hpoly
  rcases PrimeBranches.branches v hp.one_lt hx s d hs hc he with h|h
  · exact ⟨x,y,Or.inl ⟨rfl,rfl⟩,hx,h,hr,simpRoot x y hx h hr⟩
  have hy : 1 < v y := by
    by_contra! hle
    exact hx.not_ge (h.trans_le (pow_le_one₀ zero_le hle))
  exact ⟨y,x,Or.inr ⟨rfl,rfl⟩,hy,h,hr',simpRoot y x hy h hr'⟩


/-- The selected orientation is explicitly recorded. This statement needs no
separability theorem, no root multiplicity hypothesis, and no Galois action
assumptions on places. The two lifting statements use the FLT place type. -/
theorem of_stable_kernel_at_pole (hp : p.Prime) (hp2 : p ≠ 2) (data : ModularPolynomialData p)
    (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℤ)
    (hshape : data.Φ = shape p s c)
    (hb : ∀ t ∈ s, t.1 ≤ p ∧ t.2 ≤ p ∧ (t.1 < p ∨ t.2 < p))
    (hsymm : Symmetric data)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (Q : (E.toAffine.baseChange L).Point)
    (ho : addOrderOf Q = p)
    (hs : ∀ σ : L ≃ₐ[ℚ] L, ∃ k : ℕ, Point.map (W' := E.toAffine) σ.toAlgHom Q = k • Q)
    (hx : 1 < v (algebraMap ℚ L E.j))
    (hr : AtRoot data (algebraMap ℚ L E.j) (quotientJ E Q))
    (ex : Existence data) (un : Uniqueness data) :
    ∃ (a b : L) (x : Place L (modularFunctionFieldBar p)),
      ((a = algebraMap ℚ L E.j ∧ b = quotientJ E Q) ∨
       (a = quotientJ E Q ∧ b = algebraMap ℚ L E.j)) ∧
      1 < v a ∧ v b = v a ^ p ∧ x.deg = 1 ∧
      (∀ σ : L ≃ₐ[ℚ] L, arithmeticGalois (modularFunctionFieldFull p) σ • x = x) ∧
      0 < x.ord (jBar p - algebraMap L (M p) a) ∧
      0 < x.ord (jpBar p - algebraMap L (M p) b) := by
  obtain ⟨q,hq⟩ := StableVelu.jquot_rational E Q (ho.symm ▸ hp) (ho.symm ▸ hp2) hs
  change algebraMap ℚ L q = quotientJ E Q at hq
  rw [← hq] at hr ⊢
  have hr' := swap_rational (LaurentSeries ℚ) data s c hshape (symmetry_cast data hsymm) E.j q hr
  obtain ⟨a,b,hab,ha,hv,hrab,hm⟩ := choose_order v hp data s c hshape hb _ _ hx hr hr'
  obtain ⟨x,hd,hxx⟩ := ex _ _ hrab
  refine ⟨a,b,x,hab,ha,hv,hd,?_,hxx⟩
  intro σ
  have hf : σ a = a ∧ σ b = b := by
    rcases hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨σ.commutes _, σ.commutes _⟩
  exact un _ _ hrab hm _ _ (over_galois σ x a b hf.1 hf.2 hxx) hxx

end
end StablePlace
