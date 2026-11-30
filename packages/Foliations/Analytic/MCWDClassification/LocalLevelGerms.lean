module
public import MCWDClassification.LocalHolomorphicLevelModels

@[expose] public section
open Set Function Filter Topology AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- The disc potential has a nonconstant germ at every point. -/
theorem disc_holomorphic_not_eventually_constant
    (h : unitDisc → ℂ) (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (hn : ¬ ∃ c : ℂ, ∀ x, h x = c) (a : unitDisc) :
    ¬ ∃ c : ℂ, h =ᶠ[𝓝 a] (fun _ => c) := by
  rintro ⟨c, hc⟩
  obtain ⟨S, hSsub, hSo, haS⟩ := mem_nhds_iff.mp hc
  exact disc_holomorphic_nonconstant_on_open h hh hn S hSo ⟨a, haS⟩
    ⟨c, fun x hx => hSsub hx⟩

/-- Inverse sections preserve nonconstant germs of the covering potential. -/
theorem inverse_section_not_eventually_constant
    {M : Type*} [TopologicalSpace M]
    (h : unitDisc → ℂ) (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (hn : ¬ ∃ c : ℂ, ∀ x, h x = c)
    (e : OpenPartialHomeomorph unitDisc M) (y : M) (hy : y ∈ e.target) :
    ¬ ∃ c : ℂ, (h ∘ e.symm) =ᶠ[𝓝 y] (fun _ => c) := by
  rintro ⟨c, hc⟩
  have hs : e.symm y ∈ e.source := e.map_target hy
  have he : Tendsto e (𝓝 (e.symm y)) (𝓝 y) := by
    have hc : Tendsto e (𝓝 (e.symm y)) (𝓝 (e (e.symm y))) := e.continuousAt hs
    simpa only [e.right_inv hy] using hc
  have hc' := hc.comp_tendsto he
  apply disc_holomorphic_not_eventually_constant h hh hn (e.symm y)
  refine ⟨c, ?_⟩
  filter_upwards [hc', e.open_source.mem_nhds hs] with x hx hxs
  simpa only [comp_apply, e.left_inv hxs] using hx

/-- Local potentials with no constant germs anywhere in the chosen open
neighbourhood. This avoids relying on connectedness of a covering chart. -/
theorem exists_local_holomorphic_level_model_germs
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (h : unitDisc → ℂ)
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (hn : ¬ ∃ c : ℂ, ∀ x, h x = c)
    (u : M → ℝ) (hu : ∀ x, u (p.projection x) = (h x).im) (y : M) :
    ∃ (V : Set M) (q : M → ℂ), IsOpen V ∧ y ∈ V ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q V ∧
      (∀ w ∈ V, ¬ ∃ c : ℂ, q =ᶠ[𝓝 w] (fun _ => c)) ∧
      ∀ w ∈ V, u w = (q w).im := by
  obtain ⟨a, rfl⟩ := p.surjective y
  obtain ⟨e, ha, hep⟩ := p.covering.isLocalHomeomorph a
  have he : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source := by
    rw [← hep]
    exact p.holomorphic.mdifferentiableOn
  have hei := AreaDeficit.Surfaces.mdifferentiableOn_symm he
  have hloc : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (h ∘ e.symm) e.target := by
    intro w hw
    exact ((hh (e.symm w)).comp w
      ((hei w hw).mdifferentiableAt (e.open_target.mem_nhds hw))).mdifferentiableWithinAt
  refine ⟨e.target, h ∘ e.symm, e.open_target, ?_, hloc, ?_, ?_⟩
  · simpa only [hep] using e.map_source ha
  · exact fun w hw => inverse_section_not_eventually_constant h hh hn e w hw
  · intro w hw
    have hpw : p.projection (e.symm w) = w := by
      rw [hep]
      exact e.right_inv hw
    simpa only [hpw, comp_apply] using hu (e.symm w)

end MCWDClassification
