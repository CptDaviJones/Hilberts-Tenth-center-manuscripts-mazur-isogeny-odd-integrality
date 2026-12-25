import Definitions.Def_WeierstrassCurve_OddOrderSummingSet
import Definitions.Def_WeierstrassCurve_Velu
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Tactic.LinearCombination

-- Original summing sets and quotient are imported directly from FLT.
namespace StableVelu
open WeierstrassCurve Affine
open scoped Classical
noncomputable section

private theorem index_injective {G : Type} [AddCommGroup G] {Q : G} {n i j : ℕ}
    (ho : addOrderOf Q = 2*n + 1)
    (hi : i ∈ Finset.Icc 1 n) (hj : j ∈ Finset.Icc 1 n)
    (he : i • Q = j • Q ∨ i • Q = -(j • Q)) : i = j := by
  rw [Finset.mem_Icc] at hi hj
  rcases he with he | he
  · exact nsmul_injOn_Iio_addOrderOf (x:=Q)
      (show i < addOrderOf Q by omega) (show j < addOrderOf Q by omega) he
  · exfalso
    apply nsmul_ne_zero_of_lt_addOrderOf (x:=Q) (n:=i+j) (by omega) (by omega)
    rw [add_smul,he,neg_add_cancel]

private theorem half {G : Type} [AddCommGroup G] {Q : G} {n : ℕ}
    (ho : addOrderOf Q = 2*n + 1) (k : ℕ) (hk : k • Q ≠ 0) :
    ∃ j ∈ Finset.Icc 1 n, k • Q = j • Q ∨ k • Q = -(j • Q) := by
  let r := k % addOrderOf Q
  have he : r • Q = k • Q := mod_addOrderOf_nsmul Q k
  have hn : r ≠ 0 := by intro h; exact hk (by rw [← he,h,zero_smul])
  have hr : r < addOrderOf Q := Nat.mod_lt _ (by omega)
  by_cases h : r ≤ n
  · exact ⟨r, Finset.mem_Icc.mpr (by omega), Or.inl he.symm⟩
  refine ⟨addOrderOf Q - r, Finset.mem_Icc.mpr (by omega), Or.inr ?_⟩
  rw [← he, eq_neg_iff_add_eq_zero, ← add_smul, Nat.add_sub_of_le hr.le,
    addOrderOf_nsmul_eq_zero]

abbrev L := AlgebraicClosure ℚ

private theorem fixed_sum (E : WeierstrassCurve ℚ)
    (Q : (E.toAffine.baseChange L).Point) (n : ℕ) (ho : addOrderOf Q = 2*n+1)
    (σ : L ≃ₐ[ℚ] L) (hs : ∃ k : ℕ, Point.map (W' := E.toAffine) σ.toAlgHom Q = k • Q)
    (f : L × L → L)
    (hsign : ∀ x y, f (x,(E.baseChange L).toAffine.negY x y) = f (x,y))
    (hcoeff : ∀ x y, σ (f (x,y)) = f (σ x, σ y)) :
    σ (∑ T ∈ (E.baseChange L).oddOrderSummingSet Q n, f T)
      = ∑ T ∈ (E.baseChange L).oddOrderSummingSet Q n, f T := by
  let M := Point.map (W' := E.toAffine) σ.toAlgHom
  have inj : Function.Injective M := Point.map_injective (W' := E.toAffine) σ.toAlgHom
  let H := Finset.Icc 1 n
  let g := fun i : ℕ => (i • Q).coordsOrZero
  have nz (i : ℕ) (hi : i ∈ H) : i • Q ≠ 0 := by
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
    exact nsmul_ne_zero_of_lt_addOrderOf (by omega) (by omega)
  have ginj : Set.InjOn g H := by
    intro i hi j hj he
    apply index_injective ho hi hj
    left
    have hu := nz i hi
    have hv := nz j hj
    unfold g at he
    generalize i • Q = u at hu he ⊢
    generalize j • Q = v at hv he ⊢
    cases u with
    | zero => exact (hu rfl).elim
    | some a b ha =>
      cases v with
      | zero => exact (hv rfl).elim
      | some c d hc =>
        change (a,b) = (c,d) at he
        cases he
        rfl
  have rep (i : ℕ) (hi : i ∈ H) : ∃ j ∈ H,
      M (i • Q) = j • Q ∨ M (i • Q) = -(j • Q) := by
    obtain ⟨k,hk⟩ := hs
    have hn : M (i • Q) ≠ 0 := by
      intro he
      exact nz i hi (inj (he.trans (map_zero M).symm))
    change M Q = k • Q at hk
    rw [map_nsmul,hk,← mul_smul] at hn ⊢
    exact half ho _ hn
  have any (i : ℕ) : ∃ j : ℕ, i ∈ H → j ∈ H ∧
      (M (i • Q) = j • Q ∨ M (i • Q) = -(j • Q)) := by
    by_cases h : i ∈ H
    · obtain ⟨j,hj,he⟩ := rep i h
      exact ⟨j,fun _ => ⟨hj,he⟩⟩
    exact ⟨i,fun hi => (h hi).elim⟩
  choose v hv using any
  have vi : Set.InjOn v H := by
    intro i hi j hj he
    apply index_injective ho hi hj
    have e := (hv i hi).2
    rw [he] at e
    rcases e with e|e <;> rcases (hv j hj).2 with e'|e'
    · exact Or.inl (inj (e.trans e'.symm))
    · right; apply inj; rw [map_neg,e,e',neg_neg]
    · right; apply inj; rw [map_neg,e,e']
    · exact Or.inl (inj (e.trans e'.symm))
  have eq : H.image v = H := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      exact (hv i hi).1
    · exact (Finset.card_image_of_injOn vi).ge
  have negf (P : (E.toAffine.baseChange L).Point) :
      f (-P).coordsOrZero = f P.coordsOrZero := by
    cases P with
    | zero => change f (-(0 : (E.toAffine.baseChange L).Point)).coordsOrZero = _; rw [neg_zero]; rfl
    | some x y h => rw [Point.neg_some]; exact hsign x y
  have galois (P : (E.toAffine.baseChange L).Point) :
      σ (f P.coordsOrZero) = f (M P).coordsOrZero := by
    cases P with
    | zero =>
      have h := hcoeff 0 0
      rw [map_zero] at h
      exact h
    | some x y h => exact hcoeff x y
  change σ (∑ T ∈ H.image g, f T) = ∑ T ∈ H.image g, f T
  rw [Finset.sum_image ginj, map_sum]
  calc
    _ = ∑ i ∈ H, f (g (v i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      unfold g
      rw [galois]
      rcases (hv i hi).2 with he|he
      · rw [he]
      · rw [he, negf]
    _ = _ := by rw [← Finset.sum_image (f := fun i => f (g i)) vi, eq]


/-- Vélu coefficients descend together even if no nonzero generator is rational.
No reduction or level-primality hypothesis occurs in this calculation. -/
theorem velu_descends (E : WeierstrassCurve ℚ)
    (Q : (E.toAffine.baseChange L).Point) (n : ℕ) (ho : addOrderOf Q = 2*n+1)
    (hs : ∀ σ : L ≃ₐ[ℚ] L, ∃ k : ℕ, Point.map (W' := E.toAffine) σ.toAlgHom Q = k • Q) :
    ∃ V : WeierstrassCurve ℚ, V.baseChange L =
      (E.baseChange L).veluQuotient ((E.baseChange L).oddOrderSummingSet Q n) := by
  let W := E.baseChange L
  let H := W.oddOrderSummingSet Q n
  have ht : ∀ σ : L ≃ₐ[ℚ] L, σ (W.veluTSum H) = W.veluTSum H := by
    intro σ
    apply fixed_sum E Q n ho σ (hs σ) (fun P => W.veluT P.1 P.2) W.veluT_negY
    intro x y
    simp [veluT, veluGx, veluGy, W, map_ofNat]
  have hw : ∀ σ : L ≃ₐ[ℚ] L, σ (W.veluWSum H) = W.veluWSum H := by
    intro σ
    apply fixed_sum E Q n ho σ (hs σ) (fun P => W.veluW P.1 P.2) W.veluW_negY
    intro x y
    simp [veluW, veluU, veluT, veluGx, veluGy, W, map_ofNat]
  haveI : IsGalois ℚ L := by
    have e : (AlgebraicClosure.instAlgebra ℚ : Algebra ℚ L) = (inferInstance : Algebra ℚ L) :=
      Subsingleton.elim _ _
    have g := @IsAlgClosure.isGalois ℚ L _ _ (AlgebraicClosure.instAlgebra ℚ) inferInstance _
    rw [e] at g
    exact g
  obtain ⟨t,et⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) _).mpr ht
  obtain ⟨w,ew⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) _).mpr hw
  refine ⟨⟨E.a₁, E.a₂, E.a₃, E.a₄ - 5*t, E.a₆ - E.b₂*t - 7*w⟩, ?_⟩
  apply WeierstrassCurve.ext <;> try rfl
  · change algebraMap ℚ L (E.a₄ - 5*t) = _
    rw [map_sub,map_mul,map_ofNat,et]
    rfl
  · change algebraMap ℚ L (E.a₆ - E.b₂*t - 7*w) = _
    rw [map_sub,map_sub,map_mul,map_mul,map_ofNat,et,ew,← map_b₂]
    rfl

/-- Rationality of the expression used in the FLT place construction.
As in the source, proving that the discriminant is nonzero is a separate task. -/
theorem jquot_rational (E : WeierstrassCurve ℚ)
    (Q : (E.toAffine.baseChange L).Point)
    (ho : (addOrderOf Q).Prime) (hodd : addOrderOf Q ≠ 2)
    (hs : ∀ σ : L ≃ₐ[ℚ] L, ∃ k : ℕ, Point.map (W' := E.toAffine) σ.toAlgHom Q = k • Q) :
    let V := (E.baseChange L).veluQuotient
      ((E.baseChange L).oddOrderSummingSet Q (addOrderOf Q / 2))
    ∃ q : ℚ, algebraMap ℚ L q = V.c₄^3 / V.Δ := by
  intro V
  have hh : addOrderOf Q % 2 = 1 := Nat.odd_iff.mp (ho.odd_of_ne_two hodd)
  obtain ⟨U,hU⟩ := velu_descends E Q (addOrderOf Q / 2) (by omega) hs
  refine ⟨U.c₄^3/U.Δ, ?_⟩
  unfold V
  rw [← hU, WeierstrassCurve.baseChange, map_c₄, map_Δ, map_div₀, map_pow]

/-- The nonintegrality used to prove simple roots follows at any denominator prime. -/
theorem nonintegral_at_pole {x : ℚ} {p : ℕ} (hp : p.Prime) (hd : p ∣ x.den) :
    ¬ IsIntegral ℤ (algebraMap ℚ L x) := by
  intro hi
  have hx : IsIntegral ℤ x := (isIntegral_algebraMap_iff (algebraMap ℚ L).injective).mp hi
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx
  have eq : (a : ℚ) = x := by simpa using ha
  rw [← eq, Rat.den_intCast] at hd
  exact hp.not_dvd_one hd

end
end StableVelu
