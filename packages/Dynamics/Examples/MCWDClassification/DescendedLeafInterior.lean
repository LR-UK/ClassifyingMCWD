module
public import MCWDClassification.HolomorphicLevelInterior
public import MCWDClassification.FoliationSaturationCoordinate

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Manifold
namespace MCWDClassification

/-- Empty interior of a holomorphic imaginary level descends through the
actual universal covering. -/
theorem descended_im_level_interior_empty
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (h : unitDisc → ℂ)
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (hn : ¬ ∃ c : ℂ, ∀ z, h z = c)
    (u : M → ℝ) (hu : ∀ z, u (p.projection z) = (h z).im) (c : ℝ) :
    interior {x | u x = c} = ∅ := by
  apply p.surjective.preimage_injective
  rw [p.covering.isOpenMap.preimage_interior_eq_interior_preimage p.holomorphic.continuous,
    preimage_empty]
  have heq : p.projection ⁻¹' {x | u x = c} = {z | (h z).im = c} := by
    ext z
    simp only [mem_preimage, mem_ofPred_eq, hu]
  rw [heq]
  exact disc_holomorphic_im_level_interior_empty h hh hn c

/-- A chosen leaf contained in a descended imaginary level has empty interior. -/
theorem descended_coordinate_leaf_interior_empty
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (h : unitDisc → ℂ)
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (hn : ¬ ∃ c : ℂ, ∀ z, h z = c)
    (u : M → ℝ) (hu : ∀ z, u (p.projection z) = (h z).im)
    (D : SingularAnalyticFoliation M)
    (hD : ∀ x y, y ∈ D.leaf x → u y = u x) (x : M) :
    interior (D.leaf x) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  have hsub : D.leaf x ⊆ {y | u y = u x} := fun y hy => hD x y hy
  have he := descended_im_level_interior_empty p h hh hn u hu (u x)
  have hm := interior_mono hsub hy
  simp only [he, mem_empty_iff_false] at hm

/-- An open image of a set with nonempty interior cannot lie in a leaf
with empty interior. This supplies the forward-image condition needed in
the annulus argument, once openness of the iterate is available. -/
theorem open_image_not_contained_in_leaf
    {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] [ChartedSpace ℂ M]
    (D : SingularAnalyticFoliation M) (hD : ∀ x, interior (D.leaf x) = ∅)
    (f : X → M) (hf : IsOpenMap f) {K : Set X} (hK : (interior K).Nonempty) :
    ¬ ∃ x, f '' K ⊆ D.leaf x := by
  rintro ⟨y, hy⟩
  obtain ⟨x, hx⟩ := hK
  have hsub : f '' interior K ⊆ interior (D.leaf y) :=
    interior_maximal ((image_mono interior_subset).trans hy) (hf _ isOpen_interior)
  have hm := hsub ⟨x, hx, rfl⟩
  simp only [hD y, mem_empty_iff_false] at hm

/-- The projected connected-coordinate leaves used in the annulus
construction satisfy the empty-interior property without an extra
leafwise-constancy hypothesis. -/
theorem projected_coordinate_leaf_interior_empty
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (h : unitDisc → ℂ)
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (hn : ¬ ∃ c : ℂ, ∀ z, h z = c)
    (u : M → ℝ) (hu : ∀ z, u (p.projection z) = (h z).im)
    (D : SingularAnalyticFoliation M)
    (hD : ∀ a, D.leaf (p.projection a) =
      p.projection '' levelComponent (fun b => (h b).im) a) (x : M) :
    interior (D.leaf x) = ∅ := by
  apply descended_coordinate_leaf_interior_empty p h hh hn u hu D _ x
  intro y z hz
  obtain ⟨a, rfl⟩ := p.surjective y
  rw [hD a] at hz
  obtain ⟨b, hb, rfl⟩ := hz
  rw [hu, hu]
  exact levelComponent_subset (fun b => (h b).im) a hb
end MCWDClassification

