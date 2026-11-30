module
public import MCWDClassification.Prop52ActualMarkedHeightLeaf
public import MCWDClassification.CompactOrbitDiscBounds

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.AnnularCoordinateData

/-- Whole actual leaves through a compact disc seed admit representatives
in ONE fixed compact disc. This retains the bound of the paper's exhausting
arcs, which the earlier compact-leaf theorem did not expose in its output. -/
theorem prop52_compact_seed_whole_leaves_fixed_disc
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (D : ∀ n, SingularAnalyticFoliation (F.U n))
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a)
    (K : Set unitDisc) (hK : IsCompact K) :
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧ ∀ᶠ n in atTop, ∀ a ∈ K,
      (D (n+A.cutoff)).leaf ((P.cover (n+A.cutoff)).projection a) =
        levelComponent (u (n+A.cutoff)) ((P.cover (n+A.cutoff)).projection a) ∧
      IsCompact ((D (n+A.cutoff)).leaf ((P.cover (n+A.cutoff)).projection a)) ∧
      (D (n+A.cutoff)).leaf ((P.cover (n+A.cutoff)).projection a) ⊆
        (P.cover (n+A.cutoff)).projection '' {b : unitDisc | ‖(b : ℂ)‖ ≤ R} := by
  obtain ⟨s, hs, hKs⟩ := compact_disc_norm_bound K hK
  let r : ℝ := (max 0 s+1)/2
  let R : ℝ := (r+1)/2
  have hm : max 0 s < 1 := max_lt zero_lt_one hs
  have hr0 : 0 ≤ r := by dsimp [r]; linarith [le_max_left (0 : ℝ) s]
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hR0 : 0 < R := hr0.trans_lt hrR
  have hKr : ∀ a ∈ K, (a : ℂ) ∈ ball (0 : ℂ) r := by
    intro a ha
    apply mem_ball_zero_iff.mpr
    have hb := hKs a ha
    dsimp [r]
    linarith [le_max_right (0 : ℝ) s]
  have hlim : TendstoLocallyUniformly (fun n => G (n+A.cutoff)) id atTop := by
    intro v hv a
    obtain ⟨S, hSa, hS⟩ := A.limit_identity v hv a
    exact ⟨S, hSa, (tendsto_add_atTop_nat A.cutoff).eventually hS⟩
  have hconv : Convex ℝ A.domain := by
    rcases A.domain_model with heq | ⟨b, heq⟩
    · rw [heq]; exact convex_halfSpace_im_gt 0
    · rw [heq]; exact (convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt b)
  have hphiI : InjOn A.forward (ball (0 : ℂ) 1) := by
    intro a ha b hb heq
    exact (A.left_inverse a ha).symm.trans ((congrArg A.inverse heq).trans (A.left_inverse b hb))
  have hdescent (n : ℕ) (a : unitDisc) :
      u (n+A.cutoff) ((P.cover (n+A.cutoff)).projection a) =
        (A.forward (G (n+A.cutoff) a : ℂ)).im := by rw [A.coordinate_eq]; exact hu _ _
  have hfree : ∀ᶠ n in atTop, ∀ a : unitDisc, (A.deck n).val.val a ≠ a :=
    .of_forall fun n a => discDeckGroup_fixed_point_free (P.cover (n+A.cutoff))
      (A.deck n) (A.deck_nonidentity n) a
  have hlevel : ∀ᶠ n in atTop, ∀ a : unitDisc,
      (A.forward (G (n+A.cutoff) a : ℂ)).im =
        (A.forward (G (n+A.cutoff) ((A.deck n).val.val a) : ℂ)).im :=
    .of_forall fun n a => imaginary_level_eq_of_translation_equivariance
      H A.forward A.translations (G (n+A.cutoff)) (A.deck n).val
      (A.hom (n+A.cutoff) (A.deck n)) (A.equivariant (n+A.cutoff) (A.deck n)) a
  have harcs := eventually_annular_coordinate_arcs
    (fun n => G (n+A.cutoff)) (fun n => A.holomorphic (n+A.cutoff)) hlim
    (fun n => (A.deck n).val) A.deck_limit hfree A.domain hconv A.forward A.inverse
    A.forward_continuous A.inverse_continuous A.forward_maps A.inverse_maps
    A.left_inverse A.right_inverse Complex.imCLM.toLinearMap hlevel K hK hr0 hrR hR1 hKr
  have hwhole := eventually_projected_deck_arcs_eq_levelComponent
    (fun n => P.cover (n+A.cutoff)) (fun n => G (n+A.cutoff))
    (fun n => A.holomorphic (n+A.cutoff)) hlim H A.forward A.forward_continuous hphiI
    A.translations (fun n => A.hom (n+A.cutoff)) (fun n => A.equivariant (n+A.cutoff))
    A.deck A.deck_limit (fun n => (u (n+A.cutoff) : F.U (n+A.cutoff) → ℝ)) hdescent hR1
  refine ⟨R, hR0, hR1, ?_⟩
  filter_upwards [harcs, hwhole] with n hn hw
  intro a ha
  obtain ⟨β, hi, h0, h1, hb, hlev, _⟩ := hn a ha
  have heq := hw a β hi h0 h1 hb hlev
  have hcomp := projected_component_eq_of_exhausting_arc
    (P.cover (n+A.cutoff)).projection (P.cover (n+A.cutoff)).continuous
    (fun b => (A.forward (G (n+A.cutoff) b : ℂ)).im) (u (n+A.cutoff))
    (hdescent n) β β.continuous (⟨0,by simp⟩ : Icc (0 : ℝ) 1)
    (by simpa only [h0] using heq)
  rw [h0] at hcomp
  have hleaf : (D (n+A.cutoff)).leaf ((P.cover (n+A.cutoff)).projection a) =
      levelComponent (u (n+A.cutoff)) ((P.cover (n+A.cutoff)).projection a) := by
    rw [hD]
    simpa only [A.coordinate_eq] using hcomp
  have hleafarc := heq.trans hleaf.symm
  refine ⟨hleaf, ?_, ?_⟩
  · rw [← hleafarc]
    exact (isCompact_range β.continuous).image (P.cover (n+A.cutoff)).continuous
  · rw [← hleafarc]
    rintro y ⟨b, ⟨v, rfl⟩, rfl⟩
    exact ⟨β v, hb v, rfl⟩
end MCWDClassification.PreferredDiscLift.AnnularCoordinateData

