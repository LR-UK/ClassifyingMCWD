module
public import MCWDClassification.LocalHolomorphicLevelModels
public import BoundedWanderingDomains.Surfaces.OpenMapping

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- A nonconstant holomorphic self-map of the disc is open, using the
existing analytic uniqueness and surface open-mapping theorems. -/
theorem disc_nonconstant_isOpenMap (f : unitDisc → unitDisc)
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hn : ¬ ∃ c : unitDisc, ∀ x, f x = c) : IsOpenMap f := by
  have hnC : ¬ ∃ c : ℂ, ∀ x, (f x : ℂ) = c := by
    rintro ⟨c, hc⟩
    exact hn ⟨f discZero, fun x => Subtype.ext ((hc x).trans (hc discZero).symm)⟩
  apply SurfaceDynamics.isOpenMap_of_mdifferentiable_of_locally_nonconstant hf
  intro x he
  obtain ⟨S, hSsub, hSopen, hx⟩ := mem_nhds_iff.1 he
  apply disc_holomorphic_nonconstant_on_open (fun y => (f y : ℂ))
    ((mdifferentiable_subtype_val unitDisc).comp hf) hnC S hSopen ⟨x, hx⟩
  exact ⟨(f x : ℂ), fun y hy => congrArg Subtype.val (hSsub hy)⟩

/-- Holomorphic uniqueness on the open image of a nonconstant disc map:
a constant composition forces its outer holomorphic map to be constant. -/
theorem disc_constant_of_comp_constant (f g : unitDisc → unitDisc)
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g)
    (hn : ¬ ∃ c : unitDisc, ∀ x, f x = c)
    (hc : ∃ c : unitDisc, ∀ x, g (f x) = c) :
    ∃ c : unitDisc, ∀ x, g x = c := by
  by_contra hgn
  have hgnC : ¬ ∃ c : ℂ, ∀ x, (g x : ℂ) = c := by
    rintro ⟨c, hc⟩
    exact hgn ⟨g discZero, fun x => Subtype.ext ((hc x).trans (hc discZero).symm)⟩
  have ho : IsOpen (Set.range f) := by
    simpa only [image_univ] using (disc_nonconstant_isOpenMap f hf hn) univ isOpen_univ
  apply disc_holomorphic_nonconstant_on_open (fun y => (g y : ℂ))
    ((mdifferentiable_subtype_val unitDisc).comp hg) hgnC (Set.range f) ho
    ⟨f discZero, mem_range_self discZero⟩
  obtain ⟨c, hc⟩ := hc
  refine ⟨(c : ℂ), ?_⟩
  rintro y ⟨x, rfl⟩
  exact congrArg Subtype.val (hc x)

end MCWDClassification
