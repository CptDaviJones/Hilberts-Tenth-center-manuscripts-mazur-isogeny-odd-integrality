import MazurOdd.DiskJ
import MazurOdd.LargeRoot
import MazurOdd.KernelDescent

/-! Local q parameter at the actual point coming from the stable kernel.
All moduli inputs are packaged in the project's existing Moduli interface.
There is no hypothesis that p and N are distinct. -/
namespace CuspDisk
noncomputable section
open StablePlace MazurDescent AlgebraicCurve ModularCurve PoleDerivative
open WeierstrassCurve Affine
open scoped Classical
variable {N p : ℕ} [NeZero N]
def RationalPair (P : Pole N p) : Prop :=
  ∃ a b : ℚ, algebraMap ℚ L a = P.a ∧ algebraMap ℚ L b = P.b

theorem rational_pair (P : Pole N p)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (Q : (E.toAffine.baseChange L).Point)
    (hp : (addOrderOf Q).Prime) (h2 : addOrderOf Q ≠ 2)
    (hs : ∀ σ : L ≃ₐ[ℚ] L, ∃ k : ℕ, Point.map (W' := E.toAffine) σ.toAlgHom Q = k • Q)
    (h : Matches P E Q) : RationalPair P := by
  obtain ⟨u,hu⟩ := StableVelu.jquot_rational E Q hp h2 hs
  change algebraMap ℚ L u = quotientJ E Q at hu
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact ⟨E.j,u,ha.symm,hu.trans hb.symm⟩
  · exact ⟨u,E.j,hu.trans ha.symm,hb.symm⟩

/-- The oriented first coordinate, which may be the quotient j,
meets the norm hypothesis for Tate uniformization over Q_p. -/
theorem large_rational [hp : Fact p.Prime] (P : Pole N p) (a : ℚ)
    (ha : algebraMap ℚ L a = P.a) : 1 < ‖(a : ℚ_[p])‖ := by
  by_contra! h
  have hn := Rat.padicValuation_le_one_iff.mp
    ((Padic.norm_rat_le_one_iff_padicValuation_le_one p).mp h)
  have hc : IsCoprime (p : ℤ) (a.den : ℤ) := by
    exact (Nat.isCoprime_iff_coprime.mpr (hp.out.coprime_iff_not_dvd.mpr hn))
  have small : P.V.valuation (p : L) < 1 := P.V.mem_nonunits_iff.mp P.above
  have hden : 1 ≤ P.V.valuation (a.den : L) := by
    by_contra! hlt
    obtain ⟨u,v,e⟩ := hc
    have e' : (u : L) * p + v * (a.den : L) = 1 := by exact_mod_cast e
    have bad : P.V.valuation (1 : L) < 1 := by
      rw [← e']
      apply P.V.valuation.map_add_lt
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le
          ((P.V.valuation_le_one_iff _).mpr (intCast_mem P.V u))) small
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le
          ((P.V.valuation_le_one_iff _).mpr (intCast_mem P.V v))) hlt
    simp at bad
  have eq : P.a * (a.den : L) = (a.num : L) := by
    have e : a * (a.den : ℚ) = a.num := (eq_div_iff (show (a.den : ℚ) ≠ 0 by exact_mod_cast a.den_ne_zero)).mp
      a.num_div_den.symm
    rw [← ha]
    simpa only [map_mul, map_natCast, map_intCast] using congrArg (algebraMap ℚ L) e
  have le : P.V.valuation (a.num : L) ≤ 1 :=
    (P.V.valuation_le_one_iff _).mpr (intCast_mem P.V a.num)
  rw [← eq, map_mul] at le
  exact P.large.not_ge ((le_mul_of_one_le_right zero_le hden).trans le)


variable [hp : Fact p.Prime]

theorem norm_le_of_v_le (P : Pole N p) (a : ℚ)
    (ha : P.V.valuation (algebraMap ℚ L a) ≤ 1) : ‖(a : ℚ_[p])‖ ≤ 1 :=
  Padic.norm_rat_le_one (fun hd => (PoleBound.gt_one_of_dvd_den hd P.above).not_ge ha)

theorem oriented_norm (P : Pole N p) (a b : ℚ) (ha : algebraMap ℚ L a = P.a)
    (hb : algebraMap ℚ L b = P.b) : ‖(b : ℚ_[p])‖ = ‖(a : ℚ_[p])‖ ^ N := by
  have ha0 : (a : ℚ_[p]) ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans (large_rational P a ha))
  have hb0 : b ≠ 0 := by
    intro hz
    have hh : 0 < P.V.valuation P.b := by rw [P.oriented]; exact pow_pos (zero_lt_one.trans P.large) _
    rw [← hb,hz,map_zero,map_zero] at hh
    exact (lt_irrefl _) hh
  have h1 := norm_le_of_v_le P (b/a^N) (by
    rw [map_div₀,map_pow,ha,hb,map_div₀,map_pow,P.oriented]
    exact div_self_le_one _)
  have h2 := norm_le_of_v_le P (a^N/b) (by
    rw [map_div₀,map_pow,ha,hb,map_div₀,map_pow,P.oriented]
    exact div_self_le_one _)
  rw [Rat.cast_div,Rat.cast_pow,norm_div,norm_pow,div_le_iff₀ (pow_pos
    (norm_pos_iff.mpr ha0) N),one_mul] at h1
  rw [Rat.cast_div,Rat.cast_pow,norm_div,norm_pow,div_le_iff₀
    (norm_pos_iff.mpr (Rat.cast_ne_zero.mpr hb0)),one_mul] at h2
  exact le_antisymm h1 h2

theorem cast_root (d : ModularPolynomialData N) (a b : ℚ)
    (h : AtRoot d (algebraMap ℚ L a) (algebraMap ℚ L b)) :
    d.Φ.eval₂ (Polynomial.aeval (R := ℤ) (a : ℚ_[p])).toRingHom (b : ℚ_[p]) = 0 := by
  have hr (K : Type) [Field K] [CharZero K] :
      d.Φ.eval₂ (Polynomial.aeval (R := ℤ) (a : K)).toRingHom (b : K) =
      algebraMap ℚ K (d.Φ.eval₂ (Polynomial.aeval (R := ℤ) a).toRingHom b) := by
    rw [Polynomial.hom_eval₂]
    have eq : (algebraMap ℚ K).comp (Polynomial.aeval (R := ℤ) a).toRingHom =
        (Polynomial.aeval (R := ℤ) (a : K)).toRingHom := by
      refine Polynomial.ringHom_ext' (Subsingleton.elim _ _) ?_
      simp
    rw [eq]
    simp
  unfold AtRoot at h
  change d.Φ.eval₂ (Polynomial.aeval (R := ℤ) (a : L)).toRingHom (b : L) = 0 at h
  have hz := (algebraMap ℚ L).injective (((hr L).symm.trans h).trans (map_zero (algebraMap ℚ L)).symm)
  exact (hr ℚ_[p]).trans (by rw [hz,map_zero])

/-- Both integral q-expansions land at the given rational point, whose
two values determine the original degree-one place uniquely. -/
structure Parameter (P : Pole N p) where
  a : ℚ
  b : ℚ
  first : algebraMap ℚ L a = P.a
  second : algebraMap ℚ L b = P.b
  x : ℤ_[p]
  small : ‖x‖ < 1
  nz : x ≠ 0
  smallN : ‖x ^ N‖ < 1
  j : qj small = (a : ℚ_[p])
  jp : qj smallN = (b : ℚ_[p])
  unique : ∀ y : Pt N, Over y P.a P.b → y = P.x

theorem parameter_of_root (P : Pole N p) (hn : N.Prime) (d : ModularPolynomialData N)
    (sym : Symmetric d) (hu : UniqueLift) (hr : AtRoot d P.a P.b) (hpq : RationalPair P) :
    Nonempty (Parameter P) := by
  obtain ⟨S,c,eq,hS⟩ := shape_of_symmetric hn d sym
  obtain ⟨a,b,ha,hb⟩ := hpq
  have h := large_rational P a ha
  have hor := oriented_norm P a b ha hb
  obtain ⟨x,hx,hx0,hj⟩ := qj_inv _ h
  have hy : ‖x ^ N‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hx hn.ne_zero
  have hjp : qj hy = (b : ℚ_[p]) := by
    have hv : ‖qj hy‖ = ‖(a : ℚ_[p])‖^N := by
      rw [← hj, norm_qj,norm_qj,norm_pow,inv_pow]
    have hz := qj_root d hx hx0 hy
    rw [eq,hj] at hz
    have hz' := cast_root (p := p) d a b (by rwa [ha,hb])
    rw [eq] at hz'
    exact large_unique hn.one_lt h hS hv hor hz hz'
  refine ⟨⟨a,b,ha,hb,x,hx,hx0,hy,hj,hjp,?_⟩⟩
  have hs : Simple d P.a P.b := by
    apply simple_of_derivative_ne d P.a P.b hr
    unfold AtRoot at hr
    rw [eq] at hr ⊢
    exact derivative_ne P.V.valuation hn.one_lt _ _ P.large (by
      rw [P.oriented]; simpa using pow_le_pow_right₀ P.large.le hn.one_lt.le) S c hS hr
  intro y hxy
  exact hu N hn d _ _ hr hs y P.x hxy.1 hxy.2 P.ja P.jb

theorem actual_parameter (H : Moduli) (hn : N.Prime) (h2 : N ≠ 2)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (Q : (E.toAffine.baseChange L).Point)
    (ho : addOrderOf Q = N)
    (hs : ∀ σ : L ≃ₐ[ℚ] L, ∃ k : ℕ, Point.map (W' := E.toAffine) σ.toAlgHom Q = k • Q)
    (hd : p ∣ E.j.den) :
    ∃ P : Pole N p, Matches P E Q ∧ Nonempty (Parameter P) := by
  let : Fact N.Prime := ⟨hn⟩
  obtain ⟨V,u,v,y,hV,hmatch,hu,hv,hy,hf,hj,hjp⟩ :=
    actual_pole_of H.smooth H.root H.symm H.lift H.unique N hn h2 E Q ho hs p hp.out hd
  let P : Pole N p := ⟨V,hV,y,hy,hf,u,v,hj,hjp,hu,hv⟩
  have hh : Matches P E Q := hmatch
  obtain ⟨d,sym⟩ := H.symm N
  refine ⟨P,hh,parameter_of_root P hn d sym H.unique ?_
    (rational_pair P E Q (ho.symm ▸ hn) (ho.symm ▸ h2) hs hh)⟩
  have hz := actual_root_of H.smooth H.root N hn h2 d E Q ho
  rcases hh with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rwa [h₁,h₂]
  · obtain ⟨w,hw⟩ := StableVelu.jquot_rational E Q (ho.symm ▸ hn) (ho.symm ▸ h2) hs
    change algebraMap ℚ L w = quotientJ E Q at hw
    rw [h₁,h₂,← hw]
    rw [← hw] at hz
    obtain ⟨s,c,he,hb⟩ := shape_of_symmetric hn d sym
    exact swap_rational (LaurentSeries ℚ) d s c he (symmetry_cast d sym) E.j w hz
end
end CuspDisk
