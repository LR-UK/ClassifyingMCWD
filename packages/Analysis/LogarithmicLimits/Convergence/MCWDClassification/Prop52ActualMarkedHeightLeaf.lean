module
public import MCWDClassification.Prop52ActualCompactRadialModels
public import MCWDClassification.AnnularLeafIdentification

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold unitInterval
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.AnnularCoordinateData

/-- The SAME marked contracting leaf is eventually the whole global height
component. This reuses the existing Section4.7 exhausting-arc proof; the global
leaf equality is derived from the original projected-leaf description. -/
theorem prop52_eventually_base_leaf_eq_height_component
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (D : ∀ n, SingularAnalyticFoliation (F.U n))
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a) :
    ∀ᶠ n in atTop, (D (n + A.cutoff)).leaf (F.orbit z (n + A.cutoff)) =
      levelComponent (u (n + A.cutoff)) (F.orbit z (n + A.cutoff)) := by
  have hlim : TendstoLocallyUniformly (fun n => G (n + A.cutoff)) id atTop := by
    intro v hv a
    obtain ⟨S, hSa, hS⟩ := A.limit_identity v hv a
    exact ⟨S, hSa, (tendsto_add_atTop_nat A.cutoff).eventually hS⟩
  have hconvex : Convex ℝ A.domain := by
    rcases A.domain_model with heq | ⟨height, heq⟩
    · rw [heq]; exact convex_halfSpace_im_gt 0
    · rw [heq]; exact (convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt height)
  have hdescent (n : ℕ) (a : unitDisc) :
      u (n + A.cutoff) ((P.cover (n + A.cutoff)).projection a) =
        (A.forward (G (n + A.cutoff) a : ℂ)).im := by
    rw [A.coordinate_eq]
    exact hu _ _
  have hcompact := eventually_compact_translation_leaves
    (fun n => P.cover (n + A.cutoff)) (fun n => G (n + A.cutoff))
    (fun n => A.holomorphic (n + A.cutoff)) hlim H A.domain hconvex
    A.forward A.inverse A.forward_continuous A.inverse_continuous A.forward_maps A.inverse_maps
    A.left_inverse A.right_inverse A.translations
    (fun n => A.hom (n + A.cutoff)) (fun n => A.equivariant (n + A.cutoff))
    A.deck A.deck_limit (Eventually.of_forall A.deck_nonidentity)
    (fun n => (u (n + A.cutoff) : F.U (n + A.cutoff) → ℝ)) hdescent
    {discZero} isCompact_singleton (r := (1 : ℝ) / 4) (R := (1 : ℝ) / 2)
    (by norm_num) (by norm_num) (by norm_num)
    (by intro a ha; obtain rfl := mem_singleton_iff.mp ha; norm_num [discZero])
  filter_upwards [hcompact] with n hn
  obtain ⟨_, β, hi, h0, h1, heq⟩ := hn discZero (mem_singleton discZero)
  have hwhole := projected_component_eq_of_exhausting_arc
    (P.cover (n + A.cutoff)).projection (P.cover (n + A.cutoff)).continuous
    (fun a : unitDisc => (c (G (n + A.cutoff) a)).im) (u (n + A.cutoff))
    (hu (n + A.cutoff)) β β.continuous (⟨0, by simp⟩ : Icc (0 : ℝ) 1)
    (by simpa only [h0] using heq)
  rw [h0] at hwhole
  rw [← P.cover_zero (n + A.cutoff), hD]
  exact hwhole
end MCWDClassification.PreferredDiscLift.AnnularCoordinateData

