module
public import MCWDClassification.Prop52ConvexChartDilation

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification

/-- A nonidentity deck map minimizing displacement of0 cannot be a proper
positive power of another deck map. Use that root's constructed convex full
coordinate and the SAME checked strict Schwarz contraction argument. -/
theorem prop52_minimizing_deck_no_proper_nat_root
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (γ : discDeckGroup p) (hγ : γ ≠ 1)
    (hmin : ∀ δ : discDeckGroup p, δ ≠ 1 →
      ‖(γ.val.val discZero : ℂ)‖ ≤ ‖(δ.val.val discZero : ℂ)‖)
    (δ : discDeckGroup p) (m : ℕ) (hroot : δ^m = γ) : m = 1 := by
  by_contra hm
  have hm0 : m ≠ 0 := by
    intro heq
    subst m
    exact hγ (by simpa only [pow_zero] using hroot.symm)
  have hm1 : 1 < m := by omega
  have hδ : δ ≠ 1 := by intro heq; exact hγ (by simpa only [heq, one_pow] using hroot.symm)
  obtain ⟨f, hf, hi, hf0, himage, d, _, hd⟩ := prop52_exists_normalized_deck_coordinate p δ hδ
  have hconv : Convex ℝ (f '' ball (0 : ℂ) 1) := by
    rcases himage with heq | ⟨b, _, heq⟩
    · rw [heq]; exact convex_halfSpace_im_gt (-1)
    · rw [heq]; exact (convex_halfSpace_im_gt (-1)).inter (convex_halfSpace_im_lt b)
  have hpows (k : ℕ) (a : unitDisc) :
      f ((δ^k).val.val a : ℂ) = f a + (k : ℂ)*(d : ℂ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      change f (δ.val.val ((δ^k).val.val a) : ℂ) = _
      rw [hd, ih]
      push_cast
      ring
  have hfg : f (γ.val.val discZero : ℂ) = (m : ℂ)*(d : ℂ) := by
    rw [← hroot]
    simpa only [hf0, discZero, zero_add] using hpows m discZero
  have hfd : f (δ.val.val discZero : ℂ) = (d : ℂ) := by
    simpa only [discZero, hf0, zero_add] using hd discZero
  have hmR : (1 : ℝ) < m := by exact_mod_cast hm1
  have hmpos : (0 : ℝ) < m := lt_trans zero_lt_one hmR
  let scale : ℝ := 1/(m : ℝ)
  have hs : 0 < scale := div_pos zero_lt_one hmpos
  have hs1 : scale < 1 := (div_lt_one hmpos).mpr hmR
  obtain ⟨g, hg, hg0, hgrel, hgder⟩ := prop52_exists_disc_dilation_in_convex_chart
    f hf hi hf0 hconv scale hs hs1
  have hpoint : g (γ.val.val discZero) = δ.val.val discZero := by
    apply Subtype.ext
    apply hi (g (γ.val.val discZero)).property (δ.val.val discZero).property
    rw [hgrel, hfg, hfd]
    dsimp only [scale]
    push_cast
    field_simp
  have hgamma0 : γ.val.val discZero ≠ discZero := discDeckGroup_fixed_point_free p γ hγ discZero
  have hdlt : ‖deriv (planeExtension (fun a => (g a : ℂ))) 0‖ < 1 := by
    rw [hgder, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    exact hs1
  have hlt := unitDisc_norm_lt_of_deriv_norm_lt_one hg hg0 hdlt (γ.val.val discZero) hgamma0
  rw [hpoint] at hlt
  exact (not_lt_of_ge (hmin δ hδ)) hlt

/-- The integer form of displacement-minimizer primitivity: an actual
cyclic deck root can have only exponent1 or-1. -/
theorem prop52_minimizing_deck_zpow_root_exponent
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (γ : discDeckGroup p) (hγ : γ ≠ 1)
    (hmin : ∀ δ : discDeckGroup p, δ ≠ 1 →
      ‖(γ.val.val discZero : ℂ)‖ ≤ ‖(δ.val.val discZero : ℂ)‖)
    (δ : discDeckGroup p) (j : ℤ) (hroot : δ^j = γ) : j = 1 ∨ j = -1 := by
  cases j with
  | ofNat m =>
    have hroot' : δ^m = γ := by simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hroot
    have hm := prop52_minimizing_deck_no_proper_nat_root p γ hγ hmin δ m hroot'
    exact Or.inl (by simp [hm])
  | negSucc m =>
    have hroot' : (δ⁻¹)^(m+1) = γ := by simpa only [zpow_negSucc, inv_pow] using hroot
    have hm := prop52_minimizing_deck_no_proper_nat_root p γ hγ hmin (δ⁻¹) (m+1) hroot'
    have hm0 : m = 0 := by omega
    exact Or.inr (by simp [hm0])
end MCWDClassification

namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData
/-- The author's actual displacement-minimizing generators are primitive
in their SAME deck groups at every constructed stage. -/
theorem generator_no_proper_nat_root
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    (C : Prop52FullCoordinateData A) (n : ℕ)
    (δ : discDeckGroup (P.cover (n+A.cutoff))) (m : ℕ)
    (hroot : δ^m = C.generator n) : m = 1 :=
  prop52_minimizing_deck_no_proper_nat_root (P.cover (n+A.cutoff)) (C.generator n)
    (C.generator_ne n) (C.generator_minimum n) δ m hroot

/-- Integer roots of the SAME actual minimizing generators have exponent
1 or-1. This is the period-normalization endpoint for the inverse covers. -/
theorem generator_zpow_root_exponent
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    (C : Prop52FullCoordinateData A) (n : ℕ)
    (δ : discDeckGroup (P.cover (n+A.cutoff))) (j : ℤ)
    (hroot : δ^j = C.generator n) : j = 1 ∨ j = -1 :=
  prop52_minimizing_deck_zpow_root_exponent (P.cover (n+A.cutoff)) (C.generator n)
    (C.generator_ne n) (C.generator_minimum n) δ j hroot
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

