module
public import MCWDClassification.SurfaceRegularLevelMap
public import MCWDClassification.CompactCriticalLevelSelection

@[expose] public section
open Set Function Filter
open scoped Topology Manifold
namespace MCWDClassification

/-- Nonconstancy in arbitrary fixed source and target coordinates at every
point where both coordinates apply. -/
theorem fixed_coordinates_not_eventually_constant
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (f : M → N) (hf : Continuous f) (ho : IsOpenMap f)
    (c : OpenPartialHomeomorph M ℂ) (d : OpenPartialHomeomorph N ℂ)
    (w₀ : ℂ) (hc : w₀ ∈ c.target) (hd : f (c.symm w₀) ∈ d.source) :
    ¬ ∃ b : ℂ, (d ∘ f ∘ c.symm) =ᶠ[𝓝 w₀] (fun _ => b) := by
  have hn : ∀ᶠ w in 𝓝 w₀, f (c.symm w) ∈ d.source :=
    (hf.continuousAt.comp (c.continuousAt_symm hc)).preimage_mem_nhds
      (d.open_source.mem_nhds hd)
  rintro ⟨b, hb⟩
  obtain ⟨W, hWsub, hWo, hx⟩ := mem_nhds_iff.mp
    (inter_mem (c.open_target.mem_nhds hc) (inter_mem hn hb))
  have hWt : W ⊆ c.target := fun w hw => (hWsub hw).1
  have hds : f '' (c.symm '' W) ⊆ d.source := by
    rintro y ⟨a, ⟨w, hw, rfl⟩, rfl⟩
    exact (hWsub hw).2.1
  have hopen : IsOpen (d '' (f '' (c.symm '' W))) :=
    d.isOpen_image_of_subset_source (ho _ (c.isOpen_image_symm_of_subset_target hWo hWt)) hds
  have heq : d '' (f '' (c.symm '' W)) = {b} := by
    ext y
    constructor
    · rintro ⟨v, ⟨a, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
      exact (hWsub hw).2.2
    · intro hy
      have hyb : y = b := hy
      subst y
      exact ⟨f (c.symm w₀), ⟨c.symm w₀, ⟨w₀, hx, rfl⟩, rfl⟩,
        (hWsub hx).2.2⟩
  exact not_isOpen_singleton b (heq ▸ hopen)


/-- Analyticity throughout the common validity region of two fixed charts. -/
theorem analyticOnNhd_fixed_surface_coordinates
    {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (p : M) (q : N) :
    AnalyticOnNhd ℂ (chartAt ℂ q ∘ f ∘ (chartAt ℂ p).symm)
      ((chartAt ℂ p).target ∩ (chartAt ℂ p).symm ⁻¹' (f ⁻¹' (chartAt ℂ q).source)) := by
  let c := chartAt ℂ p
  let d := chartAt ℂ q
  let W := c.target ∩ c.symm ⁻¹' (f ⁻¹' d.source)
  have hWo : IsOpen W := c.symm.isOpen_inter_preimage (d.open_source.preimage hf.continuous)
  have hdiff : DifferentiableOn ℂ (d ∘ f ∘ c.symm) W := by
    intro w hw
    have hci := (mdifferentiable_chart (I := 𝓘(ℂ)) p).mdifferentiableAt_symm hw.1
    have hfi := (hf (c.symm w)).comp w hci
    have hdi := (mdifferentiable_chart (I := 𝓘(ℂ)) q).mdifferentiableAt hw.2
    exact (hdi.comp w hfi).differentiableAt.differentiableWithinAt
  intro w hw
  exact hdiff.analyticAt (hWo.mem_nhds hw)

/-- Finiteness of chart-critical points on compact subsets of the common
chart region, for an actual open holomorphic surface map. -/
theorem finite_critical_points_fixed_surface_coordinates
    {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (ho : IsOpenMap f)
    (p : M) (q : N) (K : Set ℂ) (hK : IsCompact K)
    (hsub : K ⊆ (chartAt ℂ p).target ∩
      (chartAt ℂ p).symm ⁻¹' (f ⁻¹' (chartAt ℂ q).source)) :
    {w ∈ K | deriv (chartAt ℂ q ∘ f ∘ (chartAt ℂ p).symm) w = 0}.Finite := by
  apply FunctionTheory.finite_critical_points_of_locally_nonconstant hK
    ((analyticOnNhd_fixed_surface_coordinates f hf p q).mono hsub)
  intro w hw hconst
  exact fixed_coordinates_not_eventually_constant f hf.continuous ho
    (chartAt ℂ p) (chartAt ℂ q) w (hsub hw).1 (hsub hw).2
    ⟨(chartAt ℂ q ∘ f ∘ (chartAt ℂ p).symm) w, hconst⟩

/-- Select an avoiding scalar level in a fixed surface chart region. The
scalar coordinate is evaluated on the surface, not on an auxiliary chart. -/
theorem exists_level_avoiding_fixed_surface_critical_values
    {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (ho : IsOpenMap f)
    (p : M) (q : N) (v : N → ℝ) (K : Set ℂ) (hK : IsCompact K)
    (hsub : K ⊆ (chartAt ℂ p).target ∩
      (chartAt ℂ p).symm ⁻¹' (f ⁻¹' (chartAt ℂ q).source))
    (l r : ℝ) (hlr : l < r) :
    ∃ c ∈ Ioo l r, ∀ w ∈ K, v (f ((chartAt ℂ p).symm w)) = c →
      deriv (chartAt ℂ q ∘ f ∘ (chartAt ℂ p).symm) w ≠ 0 := by
  have hnc : ∀ w ∈ K, ¬ ∀ᶠ z in 𝓝 w,
      (chartAt ℂ q ∘ f ∘ (chartAt ℂ p).symm) z =
        (chartAt ℂ q ∘ f ∘ (chartAt ℂ p).symm) w := by
    intro w hw hconst
    exact fixed_coordinates_not_eventually_constant f hf.continuous ho
      (chartAt ℂ p) (chartAt ℂ q) w (hsub hw).1 (hsub hw).2 ⟨_, hconst⟩
  obtain ⟨c, hc, hreg⟩ := exists_level_avoiding_compact_critical_values
    (chartAt ℂ q ∘ f ∘ (chartAt ℂ p).symm) (v ∘ (chartAt ℂ q).symm) K hK
    ((analyticOnNhd_fixed_surface_coordinates f hf p q).mono hsub) hnc l r hlr
  refine ⟨c, hc, ?_⟩
  intro w hw heq
  apply hreg w hw
  simpa only [comp_apply, (chartAt ℂ q).left_inv (hsub hw).2] using heq

end MCWDClassification
