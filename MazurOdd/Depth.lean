import MazurOdd.Weight
import Mathlib
/-! Multiplicative neighbourhoods of a formal arc and of its first variation. -/
namespace CuspDisk.Shrink
open PowerSeries TrivSqZeroExt
noncomputable section
variable {A : Type} [CommRing A]

def baseDual (A : Type) [CommRing A] : DualNumber A →+* A :=
  (TrivSqZeroExt.fstHom ℤ A A).toRingHom

instance local_dual [IsLocalRing A] : IsLocalRing (DualNumber A) := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  rw [isUnit_iff_isUnit_fst,isUnit_iff_isUnit_fst,fst_sub,fst_one]
  exact IsLocalRing.isUnit_or_isUnit_one_sub_self _

instance local_baseDual : IsLocalHom (baseDual A) :=
  ⟨fun _ h => isUnit_iff_isUnit_fst.mpr h⟩

instance local_const : IsLocalHom (PowerSeries.constantCoeff (R := A)) :=
  ⟨fun _ h => PowerSeries.isUnit_iff_constantCoeff.mpr h⟩

def expandDual (I : Ideal A) : Ideal (DualNumber A) where
  carrier := {x | x.fst ∈ I ∧ x.snd ∈ I}
  zero_mem' := ⟨I.zero_mem,I.zero_mem⟩
  add_mem' := fun hx hy => ⟨I.add_mem hx.1 hy.1,I.add_mem hx.2 hy.2⟩
  smul_mem' a x hx := by
    change (a*x).fst ∈ I ∧ (a*x).snd ∈ I
    rw [fst_mul,snd_mul,smul_eq_mul,op_smul_eq_mul]
    exact ⟨I.mul_mem_left _ hx.1,I.add_mem (I.mul_mem_left _ hx.2) (I.mul_mem_left _ hx.1)⟩

theorem dual_ne (I : Ideal A) (hi : I ≠ ⊤) : expandDual I ≠ ⊤ :=
  (Ideal.ne_top_iff_one _).mpr fun h => (Ideal.ne_top_iff_one _).mp hi h.1

theorem dual_mul (I J : Ideal A) (h : ∀ a ∈ I, ∀ b ∈ I, a*b ∈ J) :
    ∀ a ∈ expandDual I, ∀ b ∈ expandDual I, a*b ∈ expandDual J := by
  intro a ha b hb
  change (a*b).fst ∈ J ∧ (a*b).snd ∈ J
  rw [fst_mul,snd_mul,smul_eq_mul,op_smul_eq_mul]
  exact ⟨h _ ha.1 _ hb.1,J.add_mem (h _ ha.1 _ hb.2) (h _ ha.2 _ hb.1)⟩

theorem baseDual_square :
    ∀ a ∈ RingHom.ker (baseDual A), ∀ b ∈ RingHom.ker (baseDual A), a*b ∈ (⊥ : Ideal (DualNumber A)) := by
  intro a ha b hb
  change a.fst = 0 at ha
  change b.fst = 0 at hb
  apply Ideal.mem_bot.mpr
  ext <;> simp [ha,hb]

variable {p : ℕ} [hp : Fact p.Prime]

def depth (p k : ℕ) [Fact p.Prime] : Ideal (PS p) where
  carrier := {x | W k x}
  zero_mem' := by
    intro n
    rw [map_zero,norm_zero,zero_mul]
    exact (pow_pos (rho_pos p) _).le
  add_mem' := fun hx hy => W.add hx hy
  smul_mem' a x hx := by
    change W k (a*x)
    simpa only [zero_add] using (wt0 a).mul hx

theorem depth_ne {k : ℕ} (hk : 0 < k) : depth p k ≠ ⊤ := by
  apply (Ideal.ne_top_iff_one _).mpr
  intro h
  have hh := (show W k (1 : PS p) from h) 0
  rw [coeff_zero_eq_constantCoeff,map_one,norm_one,pow_zero,one_mul] at hh
  exact (pow_lt_one₀ (rho_pos p).le (rho_lt p) hk.ne').not_ge hh

theorem depth_mul (p k j : ℕ) [Fact p.Prime] :
    ∀ a ∈ depth p k, ∀ b ∈ depth p j, a*b ∈ depth p (k+j) :=
  fun _ ha _ hb => W.mul ha hb

def jet : PS p →+* DualNumber (PS p) where
  toFun x := ⟨x,euler x⟩
  map_zero' := by ext <;> simp [euler]
  map_one' := by ext <;> simp [euler]
  map_add' x y := by ext <;> simp [euler,mul_add]
  map_mul' x y := by
    refine TrivSqZeroExt.ext rfl ?_
    simp only [snd_mk,snd_mul,fst_mk,euler,Derivation.leibniz,smul_eq_mul,op_smul_eq_mul]
    ring

theorem jet_sub (k : ℕ) (f : PS p) (e : ℤ_[p]) (hf : W k (f - PowerSeries.C e)) :
    jet f - TrivSqZeroExt.inl (PowerSeries.C e) ∈ expandDual (depth p k) := by
  refine ⟨hf,?_⟩
  change W k (euler f - 0)
  rw [sub_zero]
  have h := hf.euler
  simpa only [euler,map_sub,derivative_C,sub_zero] using h

end
end CuspDisk.Shrink
