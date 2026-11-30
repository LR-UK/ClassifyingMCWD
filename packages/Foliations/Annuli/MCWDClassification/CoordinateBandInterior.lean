module
public import MCWDClassification.LocalSaturationBoundary

@[expose] public section
open Set Function
open scoped Topology
namespace MCWDClassification

/-- A closed coordinate band in an open neighbourhood has the corresponding
open band as its interior, and is the closure of that interior. -/
theorem coordinate_band_interior_and_closure
    {X : Type*} [TopologicalSpace X] (u : X → ℝ)
    (hu : Continuous u) (ho : IsOpenMap u)
    (A W : Set X) (hA : IsClosed A) (hW : IsOpen W)
    {a b : ℝ} (hab : a < b) (hband : A = W ∩ u ⁻¹' Icc a b) :
    interior A = W ∩ u ⁻¹' Ioo a b ∧ closure (interior A) = A := by
  have hi : interior A = W ∩ u ⁻¹' Ioo a b := by
    rw [hband, interior_inter, hW.interior_eq,
      ← ho.preimage_interior_eq_interior_preimage hu, interior_Icc]
  refine ⟨hi, Subset.antisymm ?_ ?_⟩
  · exact hA.closure_subset_iff.mpr interior_subset
  · intro x hx
    have hxband := hband ▸ hx
    have hxcl : x ∈ closure (u ⁻¹' Ioo a b) := by
      apply ho.preimage_closure_subset_closure_preimage
      simpa only [mem_preimage, closure_Ioo hab.ne] using hxband.2
    rw [hi]
    exact hW.inter_closure ⟨hxband.1, hxcl⟩

/-- Whole-leaf containment and connected coordinate slices give a global
closed-band description of the saturation and its interior. -/
theorem saturation_coordinate_band_interior_and_closure
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (D : SingularAnalyticFoliation M) (u : M → ℝ)
    (hu : Continuous u) (ho : IsOpenMap u) (K W : Set M)
    (hW : IsOpen W) (hAW : D.saturation K ⊆ W)
    (hclosed : IsClosed (D.saturation K))
    (hleaf : ∀ x ∈ K, D.leaf x = levelComponent u x)
    (hfibre : ∀ t : ℝ, IsPreconnected ({x | u x = t} ∩ W))
    {a b : ℝ} (hab : a < b) (hKi : u '' K = Icc a b) :
    D.saturation K = W ∩ u ⁻¹' Icc a b ∧
    interior (D.saturation K) = W ∩ u ⁻¹' Ioo a b ∧
    closure (interior (D.saturation K)) = D.saturation K := by
  have hKW : K ⊆ W := (D.subset_saturation K).trans hAW
  have hs := saturation_inter_eq_coordinate_band D u K W (by
    intro x hx
    rw [hleaf x hx]
    exact levelComponent_inter_eq_connected_fibre u W x (hKW hx) (hfibre (u x)))
  rw [inter_eq_left.mpr hAW, hKi] at hs
  exact ⟨hs, coordinate_band_interior_and_closure u hu ho _ W hclosed hW hab hs⟩

end MCWDClassification
