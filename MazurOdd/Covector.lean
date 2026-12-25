import MazurOdd.FromModel
/-! An integral coordinate at the unit gives an additive function on the
group of generic points, valued in differentials of the original curve. -/
noncomputable section
namespace CuspDisk.Generic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open ModularCurve AlgebraicCurve StablePlace CuspDisk.Infinity CuspDisk.Shrink
open CuspDisk.Points CuspDisk.Neron PowerSeries TrivSqZeroExt
open scoped KaehlerDifferential Classical
variable {N p : ℕ} [Fact N.Prime] [Fact p.Prime] {K : Type} [Field K]
variable [Algebra ℚ_[p] K] [Algebra L K]
variable {J : JZeroNeronIdentityComponent N}
open GoodReductionJacobian.RelativeGroupLaw
abbrev Y (J : JZeroNeronIdentityComponent N) := Pts J.comm (M N)
abbrev W (J : JZeroNeronIdentityComponent N) := Y J →+ Omega N
abbrev Test (J : JZeroNeronIdentityComponent N) (p : ℕ) [Fact p.Prime] :=
  Σ C : Chart J.comm p, ↥C.R

theorem unitM (C : Chart J.comm p) :
    ∃ e : C.R →+* M N, pt C.j J.comm e = 0 := by
  obtain ⟨e,he⟩ := lift_of_map C.j (algebraMap ℚ ℚ_[p]) (0 : Pts J.comm ℚ)
    ((algebraMap ℤ_[p] ℚ_[p]).comp C.e) (by rw [← move_pt,C.unit,map_zero,map_zero])
  exact ⟨(algebraMap ℚ (M N)).comp e,by rw [← move_pt,he,map_zero]⟩

theorem coord_exists (C : Chart J.comm p) (y : Y J) : ∃ v : C.R →+* DualNumber (M N), pt C.j J.comm v = tangent y := by
    obtain ⟨e,he⟩ := unitM C
    apply lift_of_map C.j (baseDual (M N)) _ e
    rw [he,tangent,map_sub,← move_comp,← move_comp]
    exact sub_eq_zero.mpr rfl

def coord (C : Chart J.comm p) (y : Y J) : C.R →+* DualNumber (M N) := (coord_exists C y).choose

theorem coord_pt (C : Chart J.comm p) (y : Y J) : pt C.j J.comm (coord C y) = tangent y := by
  exact (coord_exists C y).choose_spec

theorem tangent_add (x y : Y J) : tangent (x+y) = tangent x + tangent y := by
  rw [tangent,tangent,tangent,map_add,map_add]
  abel

theorem coord_add (C : Chart J.comm p) (r : C.R) (x y : Y J) :
    (coord C (x+y) r).snd = (coord C x r).snd + (coord C y r).snd := by
  obtain ⟨e,he⟩ := unitM C
  let d := baseDual (M N)
  let b := (inc (M N)).comp e
  have hb : pt C.j J.comm b = 0 := by rw [← move_pt,he,map_zero]
  have hc (z : Y J) : ∀ a, coord C z a - b a ∈ RingHom.ker d := by
    have hh : d.comp (coord C z) = d.comp b := by
      apply inj C.j (hc := J.comm)
      rw [← move_pt,← move_pt,coord_pt,hb,map_zero,tangent,map_sub,← move_comp,← move_comp]
      exact sub_eq_zero.mpr rfl
    intro a
    rw [RingHom.mem_ker,map_sub,sub_eq_zero]
    exact DFunLike.congr_fun hh a
  have h := add_coord C.j (RingHom.ker d) ⊥ (RingHom.ker_ne_top d) baseDual_square
    b (coord C x) (coord C y) (coord C (x+y)) hb (hc x) (hc y)
    (by rw [coord_pt,coord_pt,coord_pt,tangent_add]) r
  have hh := congrArg TrivSqZeroExt.snd (sub_eq_zero.mp (Ideal.mem_bot.mp h))
  rw [snd_sub,snd_add] at hh
  exact hh.trans (sub_zero _)

def covector (t : Test J p) : W J :=
  AddMonoidHom.mk' (fun y => form (coord t.1 y t.2).snd)
    (fun x y => by rw [coord_add,form,form,form,add_smul])

def space (J : JZeroNeronIdentityComponent N) (p : ℕ) [Fact p.Prime] : Submodule L (W J) :=
  Submodule.span L (Set.range (covector (J := J) (p := p)))

def Covers (p : ℕ) [Fact p.Prime] (y : Y J) : Prop :=
  ∀ f : Lat N, ∃ w ∈ space J p, w y = omega N f

def Traces (p : ℕ) [Fact p.Prime] (y : Y J) : Prop :=
  ∀ r : Nat.Primes, ∃ T : Operator J (heckeGen r),
    ∀ t : Test J p, covector t (T.action y) = heckeDiffBar N r (covector t y)

theorem trace_all (y : Y J) (h : Traces p y) (r : Nat.Primes) :
    ∃ T : Operator J (heckeGen r), ∀ w ∈ space J p,
      w (T.action y) = heckeDiffBar N r (w y) := by
  obtain ⟨T,ht⟩ := h r
  refine ⟨T,?_⟩
  intro w hw
  unfold space at hw
  induction hw using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨t,rfl⟩ := hu
    exact ht t
  | zero => simp
  | add a b _ _ ha hb => simp [map_add,ha,hb]
  | smul a b _ hb => simp [map_smul,hb]

end CuspDisk.Generic
