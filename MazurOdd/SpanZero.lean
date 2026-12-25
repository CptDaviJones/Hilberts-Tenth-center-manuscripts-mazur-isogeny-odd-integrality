import MazurOdd.PointZero
/-! Detect a linear combination of velocities after arbitrary extension
of the coefficient field. No completeness or topology on K is required. -/
namespace CuspDisk.Shrink
open PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {q : ℤ_[p]}
variable {K : Type} [Field K] [Algebra ℚ_[p] K]

def liftCoeff (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra ℚ_[p] K]
    (f : PS p) (n : ℕ) : K := algebraMap ℚ_[p] K ((coeff n f : ℤ_[p]) : ℚ_[p])

theorem span_zero {ι : Type*} (hq : ‖q‖ < 1) (u : ι → PS p)
    (hu : ∀ i, primitive hq (u i) = 0)
    (f : PS p) (hf : liftCoeff p K f ∈
      Submodule.span K (Set.range fun i => liftCoeff p K (u i))) :
    primitive hq f = 0 := by
  let Z := fun x : ℕ → K => ∀ c : K, ∀ φ : Module.Dual ℚ_[p] K,
    HasSum (fun n : ℕ => φ (c * x n) * (q : ℚ_[p])^n / (n : ℚ_[p])) 0
  have hh : Z (liftCoeff p K f) := by
    generalize liftCoeff p K f = y at hf ⊢
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      intro c φ
      have h : HasSum (term q (u i)) 0 := by
        have hx := (summable_term hq (u i)).hasSum
        change HasSum _ (primitive hq (u i)) at hx
        rwa [hu] at hx
      have hφ (x : ℚ_[p]) : φ (c * algebraMap ℚ_[p] K x) = x * φ c := by
        rw [mul_comm,← Algebra.smul_def,map_smul,smul_eq_mul]
      have hh := h.mul_right (φ c)
      rw [zero_mul] at hh
      have hh' : (fun n : ℕ => φ (c * liftCoeff p K (u i) n) * (q : ℚ_[p])^n / (n : ℚ_[p])) =
          (fun n => term q (u i) n * φ c) := by
        funext n
        rw [liftCoeff,hφ,term]
        ring
      rw [hh']
      exact hh
    | zero =>
      intro c φ
      simp
    | add x y _ _ hx hy =>
      intro c φ
      simpa only [Pi.add_apply,mul_add,map_add,add_mul,add_div,add_zero] using
        (hx c φ).add (hy c φ)
    | smul a x _ hx =>
      intro c φ
      simpa only [Pi.smul_apply,smul_eq_mul,mul_assoc] using hx (c*a) φ
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one ℚ_[p] (one_ne_zero : (1:K) ≠ 0)
  have he (x : ℚ_[p]) : φ (algebraMap ℚ_[p] K x) = x := by
    rw [← mul_one (algebraMap ℚ_[p] K x),← Algebra.smul_def,map_smul,hφ,smul_eq_mul,mul_one]
  rw [primitive_eq]
  simpa only [liftCoeff,one_mul,he] using (hh 1 φ).tsum_eq

end
end CuspDisk.Shrink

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
variable {K : Type} [Field K] [Algebra ℚ_[p] K]

omit [Algebra ℚ_[p] K] in
theorem torsion_over (hq : ‖q‖ < 1) (e : R →+* ℤ_[p]) (he : pt j hc e = 0)
    (x : Pts hc (PS p)) (h0 : move (PowerSeries.constantCoeff (R := ℤ_[p])) x = 0)
    (i : ℤ_[p] →+* K) (hi : Function.Injective i)
    (ht : IsOfFinAddOrder (move i (move (atQ hq).toRingHom x))) :
    IsOfFinAddOrder (move (atQ hq).toRingHom x) := by
  obtain ⟨m,hm,hz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
  apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
  refine ⟨m,hm,?_⟩
  obtain ⟨f,hf⟩ := lift_of_map j (PowerSeries.constantCoeff (R := ℤ_[p]))
    (m • x) e (by rw [map_nsmul,h0,smul_zero,he])
  rw [← map_nsmul,← map_nsmul,← hf,move_pt,move_pt] at hz
  have he' : pt j hc (i.comp e) = 0 := by rw [← move_pt,he,map_zero]
  have h := inj j (hz.trans he'.symm)
  have heq : (atQ hq).toRingHom.comp f = e := by
    ext a
    exact hi (DFunLike.congr_fun h a)
  rw [← map_nsmul,← hf,move_pt,heq,he]

theorem integral_of_span (hq : ‖q‖ < 1) (e : R →+* ℤ_[p]) (he : pt j hc e = 0)
    (x : Pts hc (PS p)) (h0 : move (PowerSeries.constantCoeff (R := ℤ_[p])) x = 0)
    (i : ℤ_[p] →+* K) (hi : Function.Injective i)
    (ht : IsOfFinAddOrder (move i (move (atQ hq).toRingHom x)))
    (v : R →+* DualNumber (PS p)) (hv : pt j hc v = velocity x)
    (f : PS p) (hf : liftCoeff p K f ∈
      Submodule.span K (Set.range fun r => liftCoeff p K (v r).snd)) :
    primitive hq f = 0 :=
  span_zero hq _ (point_torsion j hq e he x h0 (torsion_over j hq e he x h0 i hi ht) v hv) f hf

end CuspDisk.Points
