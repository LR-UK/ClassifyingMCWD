module
public import MCWDClassification.ControlledHolomorphicLifting
public import MCWDClassification.SurfaceChartNonconstant

@[expose] public section
open Set Function Filter
open scoped Topology Manifold
namespace MCWDClassification

/-- Uniform source and target neighbourhoods for lifting real curves through
an open holomorphic surface map, contained in any prescribed source neighbourhood. -/
theorem exists_surface_lifting_neighborhood
    {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (ho : IsOpenMap f)
    (x : M) (Ω : Set M) (hΩ : IsOpen Ω) (hxΩ : x ∈ Ω) :
    ∃ (U : Set M) (V : Set N), U ⊆ Ω ∧ IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ f x ∈ V ∧
      ∀ (γ : C(ℝ, N)) (t₀ : ℝ) (a : M), a ∈ U → (∀ t, γ t ∈ V) → γ t₀ = f a →
        ∃ η : C(ℝ, M), η t₀ = a ∧ (∀ t, η t ∈ U) ∧ ∀ t, f (η t) = γ t := by
  let c := chartAt ℂ x
  let d := chartAt ℂ (f x)
  let S := c.target ∩ c.symm ⁻¹' (Ω ∩ f ⁻¹' d.source)
  have hSo : IsOpen S :=
    c.symm.isOpen_inter_preimage (hΩ.inter (d.open_source.preimage hf.continuous))
  have hc : c x ∈ c.target := c.map_source (mem_chart_source ℂ x)
  have hxS : c x ∈ S := by
    refine ⟨hc, ?_⟩
    change c.symm (c x) ∈ Ω ∩ f ⁻¹' d.source
    rw [c.left_inv (mem_chart_source ℂ x)]
    exact ⟨hxΩ, mem_chart_source ℂ (f x)⟩
  obtain ⟨A, B, hAS, hAo, hxA, hBo, hfxB, hlift⟩ :=
    exists_holomorphic_lifting_neighborhood_within (surfaceMapInCharts f x) (c x)
      (analyticAt_surfaceMapInCharts f hf x)
      (surfaceMapInCharts_not_eventually_constant f hf.continuous ho x) S hSo hxS
  have hAt : A ⊆ c.target := fun w hw => (hAS hw).1
  let U := c.symm '' A
  let V := d.source ∩ d ⁻¹' B
  refine ⟨U, V, ?_, c.isOpen_image_symm_of_subset_target hAo hAt,
    ⟨c x, hxA, c.left_inv (mem_chart_source ℂ x)⟩,
    d.isOpen_inter_preimage hBo, ?_, ?_⟩
  · rintro y ⟨w, hw, rfl⟩
    exact (hAS hw).2.1
  · refine ⟨mem_chart_source ℂ (f x), ?_⟩
    change surfaceMapInCharts f x (chartAt ℂ x x) ∈ B at hfxB
    rw [surfaceMapInCharts_at] at hfxB
    exact hfxB
  · intro γ t₀ a ha hγ hγ0
    obtain ⟨b, hb, hba⟩ := ha
    let β : C(ℝ, ℂ) := ⟨d ∘ γ, continuousOn_univ.mp
      (d.continuousOn.comp γ.continuous.continuousOn (fun t _ => (hγ t).1))⟩
    have hβ : ∀ t, β t ∈ B := fun t => (hγ t).2
    have hβ0 : β t₀ = surfaceMapInCharts f x b := by
      change d (γ t₀) = d (f (c.symm b))
      rw [hγ0, hba]
    obtain ⟨δ, hδ0, hδA, hδeq⟩ := hlift β t₀ b hb hβ hβ0
    let η : C(ℝ, M) := ⟨c.symm ∘ δ, continuousOn_univ.mp
      (c.symm.continuousOn.comp δ.continuous.continuousOn (fun t _ => hAt (hδA t)))⟩
    refine ⟨η, ?_, ?_, ?_⟩
    · change c.symm (δ t₀) = a
      rw [hδ0, hba]
    · intro t
      exact ⟨δ t, hδA t, rfl⟩
    · intro t
      apply d.injOn ((hAS (hδA t)).2.2) (hγ t).1
      exact hδeq t

/-- Controlled neighbourhood lifting for each actual system map. -/
theorem PreferredDiscLift.system_map_lifting_neighborhood
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (n : ℕ) (x : F.U n) (Ω : Set (F.U n)) (hΩ : IsOpen Ω) (hxΩ : x ∈ Ω) :
    ∃ (U : Set (F.U n)) (V : Set (F.U (n + 1))),
      U ⊆ Ω ∧ IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ F.map n x ∈ V ∧
      ∀ (γ : C(ℝ, F.U (n + 1))) (t₀ : ℝ) (a : F.U n),
        a ∈ U → (∀ t, γ t ∈ V) → γ t₀ = F.map n a →
        ∃ η : C(ℝ, F.U n), η t₀ = a ∧ (∀ t, η t ∈ U) ∧
          ∀ t, F.map n (η t) = γ t :=
  exists_surface_lifting_neighborhood (F.map n) (F.holomorphic n)
    (P.system_map_isOpenMap n) x Ω hΩ hxΩ

end MCWDClassification
