module
public import MCWDClassification.HolomorphicLevelInterior
public import Mathlib.Topology.Perfect
public import Mathlib.Topology.DiscreteSubset

@[expose] public section
open Set Function Filter Topology AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- Open maps preserve the absence of isolated points when taking preimages. -/
theorem preperfect_preimage_of_isOpenMap
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : IsOpenMap f) (S : Set Y) (hS : Preperfect S) :
    Preperfect (f ⁻¹' S) := by
  rw [preperfect_iff_nhds]
  intro x hx U hU
  obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.mp hU
  obtain ⟨y, ⟨hyV, hyS⟩, hy⟩ := preperfect_iff_nhds.mp hS (f x) hx
    (f '' V) ((hf V hV).mem_nhds (mem_image_of_mem f hxV))
  obtain ⟨z, hz, rfl⟩ := hyV
  exact ⟨z, ⟨hVU hz, hyS⟩, fun h => hy (congrArg f h)⟩

/-- Every horizontal line is dense in itself. -/
theorem preperfect_horizontal_level (c : ℝ) : Preperfect {z : ℂ | z.im = c} := by
  rw [preperfect_iff_nhds]
  intro x hx U hU
  have ht : Continuous (fun t : ℝ => x + (t : ℂ)) :=
    continuous_const.add Complex.continuous_ofReal
  have hzero : (0 : ℝ) ∈ (fun t : ℝ => x + (t : ℂ)) ⁻¹' U := by
    simpa using mem_of_mem_nhds hU
  have hnhds : (fun t : ℝ => x + (t : ℂ)) ⁻¹' U ∈ 𝓝 (0 : ℝ) := by
    apply ht.continuousAt.preimage_mem_nhds
    simpa using hU
  obtain ⟨t, ⟨htU, _⟩, ht0⟩ := preperfect_iff_nhds.mp
    (PerfectSpace.univ_preperfect : Preperfect (univ : Set ℝ)) 0 (mem_univ 0) _ hnhds
  refine ⟨x + (t : ℂ), ⟨htU, ?_⟩, ?_⟩
  · simpa only [mem_ofPred_eq, Complex.add_im, Complex.ofReal_im, add_zero] using hx
  · intro he
    have h := congrArg Complex.re he
    simp only [Complex.add_re, Complex.ofReal_re] at h
    exact ht0 (by linarith)

/-- The holomorphic level sets occurring in the thin-case closure formula
have no isolated points, including at critical points of the potential. -/
theorem disc_holomorphic_im_level_preperfect (h : unitDisc → ℂ)
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (hn : ¬ ∃ c : ℂ, ∀ x, h x = c) (c : ℝ) :
    Preperfect {x : unitDisc | (h x).im = c} :=
  preperfect_preimage_of_isOpenMap h (disc_nonconstant_potential_isOpenMap h hh hn)
    _ (preperfect_horizontal_level c)

/-- A nonempty set with perfect closure cannot be discrete. -/
theorem not_isDiscrete_of_perfect_closure
    {X : Type*} [TopologicalSpace X] [T1Space X]
    (S : Set X) (hne : S.Nonempty) (hS : Perfect (closure S)) : ¬ IsDiscrete S := by
  intro hd
  obtain ⟨x, hx⟩ := hne
  obtain ⟨U, hU, heq⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hd x hx
  have hxU : x ∈ U := by
    have h : x ∈ U ∩ S := by rw [heq]; exact mem_singleton x
    exact h.1
  obtain ⟨y, hy, hne⟩ := preperfect_iff_nhds.mp
    (preperfect_iff_perfect_closure.mpr hS) x hx U (hU.mem_nhds hxU)
  rw [heq] at hy
  exact hne hy

end MCWDClassification
