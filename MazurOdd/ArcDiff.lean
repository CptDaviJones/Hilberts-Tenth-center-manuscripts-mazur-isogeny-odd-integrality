import MazurOdd.Weight
namespace CuspDisk.Shrink
noncomputable section
open PowerSeries Filter Topology
open scoped KaehlerDifferential PowerSeries.WithPiTopology
variable {p : ℕ} [hp : Fact p.Prime]

variable {R : Type*} [CommRing R] [Algebra ℤ_[p] R]

def pullD (φ : R →ₐ[ℤ_[p]] PS p) :
    Ω[R⁄ℤ_[p]] →+ PS p := by
  let : Algebra R (PS p) := φ.toRingHom.toAlgebra
  let : IsScalarTower ℤ_[p] R (PS p) :=
    IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  exact ((derivative ℤ_[p]).compAlgebraMap R).liftKaehlerDifferential.toAddMonoidHom

def pull (φ : R →ₐ[ℤ_[p]] PS p) :
    Ω[R⁄ℤ_[p]] →+ PS p where
  toFun w := X * pullD φ w
  map_zero' := by simp
  map_add' x y := by rw [map_add,mul_add]

theorem pull_D (φ : R →ₐ[ℤ_[p]] PS p) (x : R) :
    pull φ (KaehlerDifferential.D ℤ_[p] R x) = euler (φ x) := by
  let : Algebra R (PS p) := φ.toRingHom.toAlgebra
  let : IsScalarTower ℤ_[p] R (PS p) :=
    IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  let d := (derivative ℤ_[p]).compAlgebraMap R
  change X * d.liftKaehlerDifferential (KaehlerDifferential.D ℤ_[p] R x) = _
  rw [Derivation.liftKaehlerDifferential_comp_D]
  rfl

theorem pull_smul (φ : R →ₐ[ℤ_[p]] PS p) (x : R) (w : Ω[R⁄ℤ_[p]]) :
    pull φ (x • w) = φ x * pull φ w := by
  let : Algebra R (PS p) := φ.toRingHom.toAlgebra
  let : IsScalarTower ℤ_[p] R (PS p) :=
    IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  let d := (derivative ℤ_[p]).compAlgebraMap R
  change X * d.liftKaehlerDifferential (x • w) = φ x * (X * d.liftKaehlerDifferential w)
  rw [map_smul, Algebra.smul_def, mul_left_comm]
  rfl

theorem induction_differentials {Q : Ω[R⁄ℤ_[p]] → Prop}
    (gen : ∀ x : R, Q (KaehlerDifferential.D ℤ_[p] R x))
    (sum : ∀ x y, Q x → Q y → Q (x + y))
    (scale : ∀ (a : R) w, Q w → Q (a • w)) (w : Ω[R⁄ℤ_[p]]) : Q w := by
  have hw : w ∈ Submodule.span R (Set.range (KaehlerDifferential.D ℤ_[p] R)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hw using Submodule.span_induction with
  | mem w hw => obtain ⟨x,rfl⟩ := hw; exact gen x
  | zero => simpa only [map_zero] using gen 0
  | add x y _ _ hx hy => exact sum x y hx hy
  | smul a x _ hx => exact scale a x hx

theorem subtract_value (e : R →ₐ[ℤ_[p]] ℤ_[p]) (x : R) :
    x - algebraMap ℤ_[p] R (e x) ∈ RingHom.ker e := by
  rw [RingHom.mem_ker,map_sub,AlgHom.commutes]
  exact sub_self _

theorem pull_small (φ : R →ₐ[ℤ_[p]] PS p) (e : R →ₐ[ℤ_[p]] ℤ_[p])
    (k : ℕ) (h : ∀ x ∈ RingHom.ker e, W k (φ x))
    (w : Ω[R⁄ℤ_[p]]) : W k (pull φ w) := by
  refine induction_differentials (Q := fun v => W k (pull φ v)) ?_ ?_ ?_ w
  · intro x
    have H := h _ (subtract_value e x)
    rw [← show KaehlerDifferential.D ℤ_[p] R (x - algebraMap ℤ_[p] R (e x)) =
        KaehlerDifferential.D ℤ_[p] R x by rw [map_sub, Derivation.map_algebraMap,sub_zero],
      pull_D]
    exact H.euler
  · intro v u hv hu
    rw [map_add]
    exact hv.add hu
  · intro a v hv
    rw [pull_smul]
    exact (wt0 _ |>.mul hv).mono (by omega)

theorem pull_error (φ : R →ₐ[ℤ_[p]] PS p) (e : R →ₐ[ℤ_[p]] ℤ_[p])
    (k : ℕ) (h : ∀ x ∈ RingHom.ker e, W k (φ x))
    (v : Ω[R⁄ℤ_[p]]) (hv : v ∈ RingHom.ker e • (⊤ : Submodule R Ω[R⁄ℤ_[p]])) :
    W (k+k) (pull φ v) := by
  refine Submodule.smul_induction_on hv ?_ ?_
  · intro a ha w _
    rw [pull_smul]
    exact (h a ha).mul (pull_small φ e k h w)
  · intro u w hu hw
    rw [map_add]
    exact hu.add hw

/-- Any differential is exact modulo the augmentation ideal. -/
theorem first_jet (e : R →ₐ[ℤ_[p]] ℤ_[p]) (w : Ω[R⁄ℤ_[p]]) :
    ∃ x ∈ RingHom.ker e, w - KaehlerDifferential.D ℤ_[p] R x ∈
      RingHom.ker e • (⊤ : Submodule R Ω[R⁄ℤ_[p]]) := by
  let I := RingHom.ker e
  let J := I • (⊤ : Submodule R Ω[R⁄ℤ_[p]])
  let D := KaehlerDifferential.D ℤ_[p] R
  refine induction_differentials (Q := fun v => ∃ x ∈ I, v - D x ∈ J) ?_ ?_ ?_ w
  · intro x
    refine ⟨_,subtract_value e x,?_⟩
    rw [map_sub,Derivation.map_algebraMap,sub_zero,sub_self]
    exact J.zero_mem
  · rintro u v ⟨x,hx,he⟩ ⟨y,hy,hg⟩
    refine ⟨x+y,I.add_mem hx hy,?_⟩
    rw [map_add,add_sub_add_comm]
    exact J.add_mem he hg
  · rintro a v ⟨x,hx,he⟩
    let b := algebraMap ℤ_[p] R (e a)
    have h : D b = 0 := Derivation.map_algebraMap D _
    refine ⟨b*x,Ideal.mul_mem_left I b hx,?_⟩
    rw [D.leibniz,h,smul_zero,add_zero]
    have h1 : (a-b) • v ∈ J :=
      Submodule.smul_mem_smul (subtract_value e a) (Submodule.mem_top)
    have h2 := J.smul_mem b he
    rw [show a • v - b • D x = (a-b) • v + b • (v - D x) by
      rw [sub_smul,smul_sub]; abel]
    exact J.add_mem h1 h2

theorem square_bound (φ : R →ₐ[ℤ_[p]] PS p) (e : R →ₐ[ℤ_[p]] ℤ_[p])
    (k : ℕ) (h : ∀ x ∈ RingHom.ker e, W k (φ x))
    (x : R) (hx : x ∈ (RingHom.ker e)^2) : W (k+k) (φ x) := by
  rw [pow_two] at hx
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro a ha b hb
    rw [map_mul]
    exact (h a ha).mul (h b hb)
  · intro a b ha hb
    rw [map_add]
    exact ha.add hb

end
end CuspDisk.Shrink
