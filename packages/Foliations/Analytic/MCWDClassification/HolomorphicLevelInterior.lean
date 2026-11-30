module
public import MCWDClassification.LocalHolomorphicLevelModels
public import BoundedWanderingDomains.Surfaces.OpenMapping

@[expose] public section
open Set Function Filter Topology AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- Nonconstant holomorphic disc potentials are open, by analytic uniqueness
on each nonempty open set and the existing surface open-mapping theorem. -/
theorem disc_nonconstant_potential_isOpenMap (h : unitDisc → ℂ)
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (hn : ¬ ∃ c : ℂ, ∀ x, h x = c) : IsOpenMap h := by
  apply SurfaceDynamics.isOpenMap_of_mdifferentiable_of_locally_nonconstant hh
  intro x he
  obtain ⟨S, hSsub, hSopen, hx⟩ := mem_nhds_iff.1 he
  exact disc_holomorphic_nonconstant_on_open h hh hn S hSopen ⟨x, hx⟩
    ⟨h x, fun y hy => hSsub hy⟩

/-- Horizontal levels of a nonconstant holomorphic potential have empty
interior, the local nowhere-density step in Proposition 4.8. -/
theorem disc_holomorphic_im_level_interior_empty (h : unitDisc → ℂ)
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (hn : ¬ ∃ c : ℂ, ∀ x, h x = c) (c : ℝ) :
    interior {x : unitDisc | (h x).im = c} = ∅ := by
  have ho : IsOpenMap (fun x => (h x).im) :=
    Complex.isOpenMap_im.comp (disc_nonconstant_potential_isOpenMap h hh hn)
  have hc : Continuous (fun x => (h x).im) := Complex.continuous_im.comp hh.continuous
  change interior ((fun x => (h x).im) ⁻¹' {c}) = ∅
  rw [← ho.preimage_interior_eq_interior_preimage hc, interior_singleton, preimage_empty]

end MCWDClassification
