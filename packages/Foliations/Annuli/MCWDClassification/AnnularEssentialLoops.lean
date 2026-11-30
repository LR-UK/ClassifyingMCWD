module
public import MCWDClassification.ThinSystemRegularNeighborhoods
public import MCWDClassification.AnnularEventualArcs
public import MCWDClassification.ProjectedLoops
public import MCWDClassification.EssentialLoops

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold unitInterval
noncomputable section
namespace MCWDClassification

/-- An ambient essential loop stays essential when the containing subset grows. -/
theorem ContainsEssentialLoop.mono {M : Type*} [TopologicalSpace M]
    {S T : Set M} (hS : ContainsEssentialLoop S) (hST : S ⊆ T) : ContainsEssentialLoop T := by
  obtain ⟨x, hx, γ, hγ, hnon⟩ := hS
  exact ⟨x, hST hx, γ, hγ.trans hST, hnon⟩

/-- The covering-loop criterion already used for Lemma 2.11, applied to
an arc between distinct points of one fibre whose projection lies in S. -/
theorem containsEssentialLoop_of_projected_arc
    {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M) (S : Set M) {a b : unitDisc}
    (β : C(Icc (0 : ℝ) 1, unitDisc))
    (h0 : β 0 = a) (h1 : β 1 = b)
    (hfibre : p.projection b = p.projection a) (hne : b ≠ a)
    (hS : p.projection '' range β ⊆ S) : ContainsEssentialLoop S := by
  let Γ : Path a b := ⟨β, h0, h1⟩
  let γ := projectedLoop p Γ hfibre
  refine ⟨p.projection a, ?_, γ, ?_, ?_⟩
  · exact hS ⟨β 0, ⟨0, rfl⟩, congrArg p.projection h0⟩
  · rintro y ⟨t, rfl⟩
    exact hS ⟨β t, ⟨t, rfl⟩, rfl⟩
  · exact loop_nontrivial_of_lift_end_ne p Γ hne γ (fun _ => rfl)

namespace PreferredDiscLift.AnnularCoordinateData

/-- The small nonidentity deck maps yield a nontrivial loop in the same
preferred contracting leaf through the marked orbit, for all late times.
This retains the ambient homotopy information of the paper's joining arcs. -/
theorem eventually_marked_leaf_containsEssentialLoop
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (D : ∀ n, SingularAnalyticFoliation (F.U n))
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a) :
    ∀ᶠ n in atTop, ContainsEssentialLoop ((D n).leaf ((P.cover n).projection discZero)) := by
  have hlim : TendstoLocallyUniformly (fun n => G (n + A.cutoff)) id atTop := by
    intro v hv a
    obtain ⟨s, hsa, hs⟩ := A.limit_identity v hv a
    exact ⟨s, hsa, (tendsto_add_atTop_nat A.cutoff).eventually hs⟩
  have hconvex : Convex ℝ A.domain := by
    rcases A.domain_model with heq | ⟨h, heq⟩
    · rw [heq]; exact convex_halfSpace_im_gt 0
    · rw [heq]; exact (convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt h)
  have hfree : ∀ᶠ n in atTop, ∀ a : unitDisc, (A.deck n).val.val a ≠ a :=
    Eventually.of_forall (fun n a => discDeckGroup_fixed_point_free
      (P.cover (n + A.cutoff)) (A.deck n) (A.deck_nonidentity n) a)
  have hlevel : ∀ᶠ n in atTop, ∀ a : unitDisc,
      (A.forward (G (n + A.cutoff) a : ℂ)).im =
      (A.forward (G (n + A.cutoff) ((A.deck n).val.val a) : ℂ)).im :=
    Eventually.of_forall (fun n a => imaginary_level_eq_of_translation_equivariance
      H A.forward A.translations (G (n + A.cutoff)) (A.deck n).val
      (A.hom (n + A.cutoff) (A.deck n))
      (A.equivariant (n + A.cutoff) (A.deck n)) a)
  have harcs := eventually_annular_coordinate_arcs_with_coordinate
    (fun n => G (n + A.cutoff)) (fun n => A.holomorphic (n + A.cutoff)) hlim
    (fun n => (A.deck n).val) A.deck_limit hfree A.domain hconvex
    A.forward A.inverse A.forward_continuous A.inverse_continuous
    A.forward_maps A.inverse_maps A.left_inverse A.right_inverse
    Complex.imCLM.toLinearMap hlevel {discZero} (isCompact_singleton : IsCompact ({discZero} : Set unitDisc))
    (r := (1 : ℝ) / 4) (R := (1 : ℝ) / 2) (by norm_num) (by norm_num) (by norm_num)
    (by intro a ha; obtain rfl := mem_singleton_iff.mp ha; norm_num [discZero])
  rw [← map_add_atTop_eq_nat A.cutoff, eventually_map]
  filter_upwards [harcs] with n hn
  obtain ⟨β, hi, h0, h1, hb, hheight, hreturn, hcoord⟩ := hn discZero (mem_singleton discZero)
  have hleaf : range β ⊆ levelComponent (fun a => (c (G (n + A.cutoff) a)).im) discZero := by
    apply (isPreconnected_range β.continuous).subset_connectedComponentIn
      (show discZero ∈ range β from ⟨0, h0⟩)
    rintro a ⟨t, rfl⟩
    change (c (G (n + A.cutoff) (β t))).im = (c (G (n + A.cutoff) discZero)).im
    have ht := hheight t
    change (A.forward (G (n + A.cutoff) (β t) : ℂ)).im =
      (A.forward (G (n + A.cutoff) discZero : ℂ)).im at ht
    simpa only [A.coordinate_eq] using ht
  apply containsEssentialLoop_of_projected_arc (P.cover (n + A.cutoff)) _ β h0 h1
    ((A.deck n).property discZero)
    (discDeckGroup_fixed_point_free (P.cover (n + A.cutoff)) (A.deck n)
      (A.deck_nonidentity n) discZero)
  rw [hD]
  exact image_mono hleaf

end PreferredDiscLift.AnnularCoordinateData
end MCWDClassification
