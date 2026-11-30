module
public import MCWDClassification.ConformalAnnulusComparison
public import Mathlib.Topology.Sequences

@[expose] public section
open Set Function Filter Topology
noncomputable section
namespace MCWDClassification

/-- A continuous extension limit at a source boundary point cannot lie
inside the target of the coordinate homeomorphism. -/
theorem coordinate_boundary_limit_not_mem_target
    (e : OpenPartialHomeomorph ℂ ℂ) (f : ℂ → ℂ) (x : ℂ)
    (hx : x ∈ closure e.source) (hxout : x ∉ e.source)
    (hf : ContinuousAt f x) (heq : EqOn f e e.source) : f x ∉ e.target := by
  intro htarget
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp hx
  have hlim := (e.symm.continuousAt htarget).tendsto.comp (hf.tendsto.comp ht)
  have hevery : ∀ n, e.symm (f (u n)) = u n := by
    intro n
    rw [heq (hu n)]
    exact e.left_inv (hu n)
  have hulim : Tendsto u atTop (𝓝 (e.symm (f x))) := by
    simpa only [Function.comp_def, hevery] using hlim
  have hvalue : e.symm (f x) = x := tendsto_nhds_unique hulim ht
  have hsource := e.map_target htarget
  rw [hvalue] at hsource
  exact hxout hsource

/-- Such a limit lies on the target frontier. This applies to conformal
annulus coordinates once an analytic extension supplies continuity. -/
theorem coordinate_boundary_limit_mem_frontier
    (e : OpenPartialHomeomorph ℂ ℂ) (f : ℂ → ℂ) (x : ℂ)
    (hx : x ∈ closure e.source) (hxout : x ∉ e.source)
    (hf : ContinuousAt f x) (heq : EqOn f e e.source) : f x ∈ frontier e.target := by
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp hx
  have hcl : f x ∈ closure e.target :=
    isClosed_closure.mem_of_tendsto (hf.tendsto.comp ht) (Eventually.of_forall (by
      intro n
      apply subset_closure
      change f (u n) ∈ e.target
      rw [heq (hu n)]
      exact e.map_source (hu n)))
  have hout := coordinate_boundary_limit_not_mem_target e f x hx hxout hf heq
  exact ⟨hcl, fun hi => hout (interior_subset hi)⟩

/-- Approaching a point outside a coordinate domain forces its image to
leave every compact subset of the target. No boundary extension is assumed. -/
theorem coordinate_eventually_outside_compact_target
    (e : OpenPartialHomeomorph ℂ ℂ) (x : ℂ) (hx : x ∉ e.source)
    (K : Set ℂ) (hK : IsCompact K) (hKt : K ⊆ e.target) :
    ∀ᶠ z in 𝓝[e.source] x, e z ∉ K := by
  have hc : IsCompact (e.symm '' K) :=
    hK.image_of_continuousOn (e.symm.continuousOn.mono hKt)
  have hout : x ∉ e.symm '' K := by
    rintro ⟨y, hy, rfl⟩
    exact hx (e.map_target (hKt hy))
  have hn : (e.symm '' K)ᶜ ∈ 𝓝 x := hc.isClosed.isOpen_compl.mem_nhds hout
  filter_upwards [mem_nhdsWithin_of_mem_nhds hn, self_mem_nhdsWithin] with z hz hzs
  intro hzK
  exact hz ⟨e z, hzK, e.left_inv hzs⟩


/-- A closed radial band is a compact subset of the complex plane. -/
theorem isCompact_closed_radial_band (a b : ℝ) :
    IsCompact {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} := by
  apply (isCompact_closedBall (0 : ℂ) b).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  · intro z hz
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz.2

/-- Near a source boundary, annulus coordinates avoid any closed middle band. -/
theorem annulus_coordinate_eventually_avoids_middle_band
    (e : OpenPartialHomeomorph ℂ ℂ) (x : ℂ) (hx : x ∉ e.source)
    (r a b : ℝ) (ht : e.target = {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1})
    (hra : r < a) (hb : b < 1) :
    ∀ᶠ z in 𝓝[e.source] x, ‖e z‖ < a ∨ b < ‖e z‖ := by
  have hsub : {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} ⊆ e.target := by
    intro z hz
    rw [ht]
    exact ⟨hra.trans_le hz.1, hz.2.trans_lt hb⟩
  filter_upwards [coordinate_eventually_outside_compact_target e x hx _
    (isCompact_closed_radial_band a b) hsub] with z hz
  change ¬ (a ≤ ‖e z‖ ∧ ‖e z‖ ≤ b) at hz
  rcases lt_or_ge (‖e z‖) a with h | h
  · exact Or.inl h
  · exact Or.inr (lt_of_not_ge (fun h' => hz ⟨h, h'⟩))

/-- A connected set whose coordinate image avoids a middle band lies
entirely on one side of that band. -/
theorem connected_coordinate_image_one_side
    (e : OpenPartialHomeomorph ℂ ℂ) (C : Set ℂ)
    (hC : IsPreconnected C) (hCs : C ⊆ e.source)
    (a b : ℝ) (hab : a ≤ b)
    (havoid : ∀ z ∈ C, ‖e z‖ < a ∨ b < ‖e z‖) :
    (∀ z ∈ C, ‖e z‖ < a) ∨ (∀ z ∈ C, b < ‖e z‖) := by
  have hi := hC.image e (e.continuousOn.mono hCs)
  have hd : Disjoint {w : ℂ | ‖w‖ < a} {w : ℂ | b < ‖w‖} := by
    apply Set.disjoint_left.mpr
    intro w hw hw'
    exact (not_lt_of_ge hab) (hw'.trans hw)
  have hs : e '' C ⊆ {w : ℂ | ‖w‖ < a} ∪ {w : ℂ | b < ‖w‖} := by
    rintro w ⟨z, hz, rfl⟩
    exact havoid z hz
  rcases hi.subset_or_subset (isOpen_lt continuous_norm continuous_const)
      (isOpen_lt continuous_const continuous_norm) hd hs with h | h
  · exact Or.inl (fun z hz => h ⟨z, hz, rfl⟩)
  · exact Or.inr (fun z hz => h ⟨z, hz, rfl⟩)


/-- A compact subset of a round annulus stays uniformly away from both
boundary circles. -/
theorem compact_subset_round_annulus_radial_bounds
    (K : Set ℂ) (hK : IsCompact K) (r : ℝ) (hr : r < 1)
    (hsub : K ⊆ {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1}) :
    ∃ a b : ℝ, r < a ∧ b < 1 ∧ ∀ z ∈ K, a ≤ ‖z‖ ∧ ‖z‖ ≤ b := by
  rcases K.eq_empty_or_nonempty with h | h
  · refine ⟨(r + 1) / 2, (r + 1) / 2, by linarith, by linarith, ?_⟩
    simp [h]
  · obtain ⟨u, hu, hmin⟩ := hK.exists_isMinOn h continuous_norm.continuousOn
    obtain ⟨v, hv, hmax⟩ := hK.exists_isMaxOn h continuous_norm.continuousOn
    exact ⟨‖u‖, ‖v‖, (hsub hu).1, (hsub hv).2,
      fun z hz => ⟨hmin hz, hmax hz⟩⟩

/-- Compact-target escape holds uniformly on both source boundary collars. -/
theorem annulus_coordinate_uniform_compact_escape
    (e : OpenPartialHomeomorph ℂ ℂ) (r : ℝ) (hr : r < 1)
    (hs : e.source = {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1})
    (K : Set ℂ) (hK : IsCompact K) (hKt : K ⊆ e.target) :
    ∃ a b : ℝ, r < a ∧ b < 1 ∧
      ∀ z ∈ e.source, (‖z‖ < a ∨ b < ‖z‖) → e z ∉ K := by
  have hc : IsCompact (e.symm '' K) :=
    hK.image_of_continuousOn (e.symm.continuousOn.mono hKt)
  have hsub : e.symm '' K ⊆ {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} := by
    rintro z ⟨w, hw, rfl⟩
    rw [← hs]
    exact e.map_target (hKt hw)
  obtain ⟨a, b, ha, hb, hbound⟩ :=
    compact_subset_round_annulus_radial_bounds _ hc r hr hsub
  refine ⟨a, b, ha, hb, ?_⟩
  intro z hz hside hmem
  have h := hbound z ⟨e z, hmem, e.left_inv hz⟩
  rcases hside with hside | hside
  · exact (not_lt_of_ge h.1) hside
  · exact (not_lt_of_ge h.2) hside

end MCWDClassification
