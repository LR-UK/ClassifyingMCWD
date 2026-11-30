module
public import MCWDClassification.Prop52CommonCoordinateNeighbourhood
public import MCWDClassification.CoverCompactConnectedExhaustion

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.AnnularCoordinateData

/-- Actual pullback height convergence puts a common covering-disc
neighbourhood inside the marked actual height component at all late times. -/
theorem prop52_common_disc_in_actual_height_component
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (l r : ℝ) (h0 : l < (c discZero).im ∧ (c discZero).im < r) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ᶠ n in atTop, ∀ a : unitDisc, ‖(a : ℂ)‖ ≤ ε →
      (P.cover (n + A.cutoff)).projection a ∈ connectedComponentIn
        ((u (n + A.cutoff)) ⁻¹' Ioo l r) (F.orbit z (n + A.cutoff)) := by
  obtain ⟨ε, hε, hsmall⟩ := A.prop52_small_disc_maps_into_open
    {w : ℂ | l < w.im ∧ w.im < r}
    ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)) h0
  let δ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  refine ⟨δ, hδ, hδ1, ?_⟩
  filter_upwards [hsmall] with n hn
  have hproj : (P.cover (n + A.cutoff)).projection '' {a : unitDisc | ‖(a : ℂ)‖ ≤ δ} ⊆
      connectedComponentIn ((u (n + A.cutoff)) ⁻¹' Ioo l r) (F.orbit z (n + A.cutoff)) := by
    apply ((isConnected_disc_norm_sublevel δ hδ.le hδ1).isPreconnected.image _
      (P.cover (n + A.cutoff)).continuous.continuousOn).subset_connectedComponentIn
      (show F.orbit z (n + A.cutoff) ∈ (P.cover (n + A.cutoff)).projection ''
          {a : unitDisc | ‖(a : ℂ)‖ ≤ δ} from
        ⟨discZero, by change ‖(discZero : ℂ)‖ ≤ δ; simpa only [discZero, norm_zero] using hδ.le, P.cover_zero _⟩)
    rintro x ⟨a, ha, rfl⟩
    change u (n + A.cutoff) ((P.cover (n + A.cutoff)).projection a) ∈ Ioo l r
    rw [hu]
    exact hn a (ha.trans_lt hδε)
  intro a ha
  exact hproj ⟨a, ha, rfl⟩
end MCWDClassification.PreferredDiscLift.AnnularCoordinateData

namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData
/-- The ACTUAL height-band preimage components contain one fixed horizontal
strip around the real axis. The band and cover maps are the retained actual
ones; uniform strip containment follows from inverse convergence and shrinking
periods, and is not an interface field. -/
theorem exists_common_strip_in_actual_height_component_preimages
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    (C : Prop52FullCoordinateData A) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    {D : ∀ n, SingularAnalyticFoliation (F.U n)} (N : Prop52NormalizedPlaneData F z u D)
    (l r : ℝ) (h0 : l < (c discZero).im ∧ (c discZero).im < r)
    (B : ∀ n, TopologicalSpace.Opens (F.U (n + A.cutoff)))
    (hB : ∀ᶠ n in atTop, (B n : Set (F.U (n + A.cutoff))) = connectedComponentIn
      ((u (n + A.cutoff)) ⁻¹' Ioo l r) (F.orbit z (n + A.cutoff))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      {ζ : ℂ | |ζ.im| < δ} ⊆ connectedComponentIn
        ((C.planeChart n).target ∩ (C.projectedCoordinate N n) ⁻¹'
          (N.embedding (n + A.cutoff) '' (B n : Set (F.U (n + A.cutoff))))) 0 := by
  obtain ⟨ε, hε, _, hdisc⟩ := A.prop52_common_disc_in_actual_height_component u hu l r h0
  obtain ⟨ρ, hρ, hinv⟩ := C.exists_common_small_inverse_ball hc ε hε
  refine ⟨ρ / 2, half_pos hρ, ?_⟩
  filter_upwards [hB, hdisc, hinv, C.projectedCoordinate_periods N,
    C.period_limit.eventually (gt_mem_nhds (half_pos hρ))] with n hBn hdn hin hp htn
  let Ω := N.embedding (n + A.cutoff) '' (B n : Set (F.U (n + A.cutoff)))
  let S := (C.planeChart n).target ∩ (C.projectedCoordinate N n) ⁻¹' Ω
  let T := connectedComponentIn S 0
  have hballS : ball (0 : ℂ) ρ ⊆ S := by
    intro ζ hζ
    have hzi := hin ζ (mem_ball_zero_iff.mp hζ).le
    refine ⟨hzi.1, ?_⟩
    have hinside : (C.planeChart n).symm ζ ∈ ball (0 : ℂ) 1 := by
      simpa only [C.planeChart_source] using (C.planeChart n).map_target hzi.1
    let a : unitDisc := ⟨(C.planeChart n).symm ζ, hinside⟩
    have haB : (P.cover (n + A.cutoff)).projection a ∈ B n := by
      change (P.cover (n + A.cutoff)).projection a ∈ (B n : Set (F.U (n + A.cutoff)))
      rw [hBn]
      exact hdn a hzi.2.le
    have heq : C.coordinate n a = ζ := by
      have h := (C.planeChart n).right_inv hzi.1
      simpa only [C.planeChart_apply] using h
    change C.projectedCoordinate N n ζ ∈ Ω
    rw [← heq, C.projectedCoordinate_at_disc]
    exact ⟨(P.cover (n + A.cutoff)).projection a, haB, rfl⟩
  have hballT : ball (0 : ℂ) ρ ⊆ T :=
    isPreconnected_ball.subset_connectedComponentIn (mem_ball_self hρ) hballS
  have htrace (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (C.period n)) : (s : ℂ) ∈ S := by
    apply hballS
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact hs.2.trans_lt (htn.trans (half_lt_self hρ))
  have hperiod := MCWDClassification.prop52_periodic_preimage_component
    (C.planeChart n).target Ω (C.projectedCoordinate N n) (C.period n) hp.1
    (C.domain_add_real n) (fun ζ hζ => (hp.2 ζ hζ).2) htrace
  exact MCWDClassification.prop52_horizontal_strip_of_periodic_ball T ρ (C.period n)
    hρ hp.1 htn hballT hperiod
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

