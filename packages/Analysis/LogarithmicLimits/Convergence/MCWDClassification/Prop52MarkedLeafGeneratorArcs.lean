module
public import MCWDClassification.Prop52RealFundamentalLifts
public import MCWDClassification.AnnularEssentialLoops

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold unitInterval
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

/-- The SAME minimizing generator used by the full coordinate also has a
joining arc in the ACTUAL preferred contracting leaf. This reuses the
already established Section4.7 arc construction with this generator family,
so the real fundamental loop can be compared with the source's marked leaf. -/
theorem minimizing_generator_marked_leaf_arc
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    (C : Prop52FullCoordinateData A)
    (D : ∀ n, SingularAnalyticFoliation (F.U n))
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a) :
    ∀ᶠ n in atTop, ∃ β : C(Icc (0 : ℝ) 1, unitDisc), Injective β ∧
      β 0 = discZero ∧ β 1 = (C.generator n).val.val discZero ∧
      (P.cover (n + A.cutoff)).projection '' range β ⊆
        (D (n + A.cutoff)).leaf (F.orbit z (n + A.cutoff)) := by
  have hlim : TendstoLocallyUniformly (fun n => G (n + A.cutoff)) id atTop := by
    intro v hv a
    obtain ⟨s, hsa, hs⟩ := A.limit_identity v hv a
    exact ⟨s, hsa, (tendsto_add_atTop_nat A.cutoff).eventually hs⟩
  have hconvex : Convex ℝ A.domain := by
    rcases A.domain_model with heq | ⟨h, heq⟩
    · rw [heq]; exact convex_halfSpace_im_gt 0
    · rw [heq]; exact (convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt h)
  have hfree : ∀ᶠ n in atTop, ∀ a : unitDisc, (C.generator n).val.val a ≠ a :=
    Eventually.of_forall (fun n a => discDeckGroup_fixed_point_free
      (P.cover (n + A.cutoff)) (C.generator n) (C.generator_ne n) a)
  have hlevel : ∀ᶠ n in atTop, ∀ a : unitDisc,
      (A.forward (G (n + A.cutoff) a : ℂ)).im =
        (A.forward (G (n + A.cutoff) ((C.generator n).val.val a) : ℂ)).im :=
    Eventually.of_forall (fun n a => imaginary_level_eq_of_translation_equivariance
      H A.forward A.translations (G (n + A.cutoff)) (C.generator n).val
      (A.hom (n + A.cutoff) (C.generator n))
      (A.equivariant (n + A.cutoff) (C.generator n)) a)
  have harcs := eventually_annular_coordinate_arcs_with_coordinate
    (fun n => G (n + A.cutoff)) (fun n => A.holomorphic (n + A.cutoff)) hlim
    (fun n => (C.generator n).val) C.generator_limit hfree A.domain hconvex
    A.forward A.inverse A.forward_continuous A.inverse_continuous
    A.forward_maps A.inverse_maps A.left_inverse A.right_inverse
    Complex.imCLM.toLinearMap hlevel {discZero} (isCompact_singleton : IsCompact ({discZero} : Set unitDisc))
    (r := (1 : ℝ) / 4) (R := (1 : ℝ) / 2) (by norm_num) (by norm_num) (by norm_num)
    (by intro a ha; obtain rfl := mem_singleton_iff.mp ha; norm_num [discZero])
  filter_upwards [harcs] with n hn
  obtain ⟨β, hi, h0, h1, _, hheight, _, _⟩ := hn discZero (mem_singleton discZero)
  have hleaf : range β ⊆ levelComponent (fun a => (c (G (n + A.cutoff) a)).im) discZero := by
    apply (isPreconnected_range β.continuous).subset_connectedComponentIn
      (show discZero ∈ range β from ⟨0, h0⟩)
    rintro a ⟨t, rfl⟩
    have h := hheight t
    change (A.forward (G (n + A.cutoff) (β t) : ℂ)).im =
      (A.forward (G (n + A.cutoff) discZero : ℂ)).im at h
    change (c (G (n + A.cutoff) (β t))).im = (c (G (n + A.cutoff) discZero)).im
    simpa only [A.coordinate_eq] using h
  refine ⟨β, hi, h0, h1, ?_⟩
  rw [← P.cover_zero, hD]
  exact image_mono hleaf

end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData


