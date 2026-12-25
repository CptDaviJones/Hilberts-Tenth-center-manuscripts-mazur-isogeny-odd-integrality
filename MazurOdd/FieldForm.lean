import MazurOdd.Covector
/-! Naturality of the generic logarithmic derivative on extending the
ground function field. We allow a completely arbitrary linear test on
the target differential module. -/
noncomputable section
namespace CuspDisk.Generic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open ModularCurve AlgebraicCurve StablePlace CuspDisk.Infinity CuspDisk.Shrink
open CuspDisk.Points CuspDisk.Neron PowerSeries TrivSqZeroExt
open scoped KaehlerDifferential Classical
variable {N p : ℕ} [Fact N.Prime] [Fact p.Prime] {K : Type} [Field K]
variable [Algebra L K]
variable {J : JZeroNeronIdentityComponent N}

open AlgebraicCurve.Differential
namespace FieldForm

variable (ℓ : Module.Dual K Ω[K⁄L])

def dualJet : K →+* DualNumber K where
  toFun x := ⟨x,ℓ (KaehlerDifferential.D L K x)⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by
    refine TrivSqZeroExt.ext rfl ?_
    simp only [snd_mk,snd_mul,fst_mk,op_smul_eq_mul,smul_eq_mul,Derivation.leibniz,
      map_add,map_smul]
    ring

def changePoint (y : Pts J.comm K) : Pts J.comm (DualNumber K) :=
  move (dualJet ℓ) y - move (inc K) y

theorem unitK (C : Chart J.comm p) :
    ∃ e : C.R →+* K, pt C.j J.comm e = 0 := by
  obtain ⟨e,he⟩ := lift_of_map C.j (algebraMap ℚ ℚ_[p]) (0 : Pts J.comm ℚ)
    ((algebraMap ℤ_[p] ℚ_[p]).comp C.e) (by rw [← move_pt,C.unit,map_zero,map_zero])
  exact ⟨((algebraMap L K).comp (algebraMap ℚ L)).comp e,by rw [← move_pt,he,map_zero]⟩

theorem coordK_exists (C : Chart J.comm p) (y : Pts J.comm K) :
    ∃ v : C.R →+* DualNumber K, pt C.j J.comm v = changePoint ℓ y := by
  obtain ⟨e,he⟩ := unitK (K := K) C
  apply lift_of_map C.j (baseDual K) _ e
  rw [he,changePoint,map_sub,← move_comp,← move_comp]
  exact sub_eq_zero.mpr rfl

def coordK (C : Chart J.comm p) (y : Pts J.comm K) : C.R →+* DualNumber K :=
  (coordK_exists ℓ C y).choose

theorem coordK_pt (C : Chart J.comm p) (y : Pts J.comm K) :
    pt C.j J.comm (coordK ℓ C y) = changePoint ℓ y := (coordK_exists ℓ C y).choose_spec

theorem change_add (x y : Pts J.comm K) :
    changePoint ℓ (x+y) = changePoint ℓ x + changePoint ℓ y := by
  rw [changePoint,changePoint,changePoint,map_add,map_add]
  abel

theorem coordK_add (C : Chart J.comm p) (r : C.R) (x y : Pts J.comm K) :
    (coordK ℓ C (x+y) r).snd = (coordK ℓ C x r).snd + (coordK ℓ C y r).snd := by
  obtain ⟨e,he⟩ := unitK (K := K) C
  let d := baseDual K
  let b := (inc K).comp e
  have hb : pt C.j J.comm b = 0 := by rw [← move_pt,he,map_zero]
  have hc (z : Pts J.comm K) : ∀ a, coordK ℓ C z a - b a ∈ RingHom.ker d := by
    have hh : d.comp (coordK ℓ C z) = d.comp b := by
      apply inj C.j (hc := J.comm)
      rw [← move_pt,← move_pt,coordK_pt,hb,map_zero,changePoint,map_sub,← move_comp,← move_comp]
      exact sub_eq_zero.mpr rfl
    intro a
    rw [RingHom.mem_ker,map_sub,sub_eq_zero]
    exact DFunLike.congr_fun hh a
  have h := add_coord C.j (RingHom.ker d) ⊥ (RingHom.ker_ne_top d) baseDual_square
    b (coordK ℓ C x) (coordK ℓ C y) (coordK ℓ C (x+y)) hb (hc x) (hc y)
    (by rw [coordK_pt,coordK_pt,coordK_pt,change_add]) r
  have hh := congrArg TrivSqZeroExt.snd (sub_eq_zero.mp (Ideal.mem_bot.mp h))
  rw [snd_sub,snd_add] at hh
  exact hh.trans (sub_zero _)

def testK (s : Test J p) : Pts J.comm K →+ K :=
  AddMonoidHom.mk' (fun y => (coordK ℓ s.1 y s.2).snd) (coordK_add ℓ s.1 s.2)

theorem constant_zero (s : Test J p) (b : Pts J.comm L) :
    testK ℓ s (move (algebraMap L K) b) = 0 := by
  have he : (dualJet ℓ).comp (algebraMap L K) = (inc K).comp (algebraMap L K) := by
    ext1 x
    refine TrivSqZeroExt.ext rfl ?_
    change ℓ (KaehlerDifferential.D L K (algebraMap L K x)) = 0
    rw [Derivation.map_algebraMap,map_zero]
  have hc : coordK ℓ s.1 (move (algebraMap L K) b) = coordK ℓ s.1 0 := by
    apply inj s.1.j (hc := J.comm)
    rw [coordK_pt,coordK_pt,changePoint,changePoint,← move_comp,← move_comp,he,
      map_zero,map_zero,sub_self,sub_self]
  exact (congrArg (fun f : s.1.R →+* DualNumber K => (f s.2).snd) hc).trans
    (map_zero (testK ℓ s))

theorem jet_natural (i : M N →ₐ[L] K) :
    (dualJet ℓ).comp i.toRingHom =
      (twist i.toRingHom (ℓ (KaehlerDifferential.D L K (i (jBar N)⁻¹)))).comp (jetField N) := by
  ext1 f
  refine TrivSqZeroExt.ext rfl ?_
  have h : KaehlerDifferential.D L (M N) f =
      speed f • KaehlerDifferential.D L (M N) (jBar N)⁻¹ :=
    (diff_basis _).choose_spec
  have e := congrArg (pullbackAlong i) h
  rw [pullbackAlong_D,pullbackAlong_smul,pullbackAlong_D] at e
  change ℓ (KaehlerDifferential.D L K (i f)) =
    i (speed f) * ℓ (KaehlerDifferential.D L K (i (jBar N)⁻¹))
  rw [e,map_smul,smul_eq_mul]

theorem natural (s : Test J p) (i : M N →ₐ[L] K) (y : Y J) :
    testK ℓ s (move i.toRingHom y) = ℓ (pullbackAlong i (covector s y)) := by
  let g := twist i.toRingHom (ℓ (KaehlerDifferential.D L K (i (jBar N)⁻¹)))
  have hi : g.comp (inc (M N)) = (inc K).comp i.toRingHom := by
    ext f <;> simp [g,twist,inc]
  have hc : coordK ℓ s.1 (move i.toRingHom y) = g.comp (coord s.1 y) := by
    apply inj s.1.j (hc := J.comm)
    rw [coordK_pt,← move_pt,coord_pt,tangent,changePoint,map_sub,← move_comp,
      ← move_comp,← move_comp,← move_comp,hi,jet_natural]
  change (coordK ℓ s.1 (move i.toRingHom y) s.2).snd =
    ℓ (pullbackAlong i (form (coord s.1 y s.2).snd))
  rw [hc,form,pullbackAlong_smul,pullbackAlong_D,map_smul,smul_eq_mul]
  rfl

end FieldForm
end CuspDisk.Generic
