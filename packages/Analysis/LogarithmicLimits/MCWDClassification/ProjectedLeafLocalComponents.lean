module
public import MCWDClassification.ConnectedCountableLevels
public import MCWDClassification.CountableDeckLevels

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- Local plaques of a projected coordinate leaf are the level components
of the coordinate in an inverse covering chart. Countability of deck
translates rules out a connected plaque spanning different levels. -/
theorem projected_coordinate_leaf_local_component
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (u : unitDisc → ℝ) (hu : Continuous u)
    (ht : ∀ γ : discDeckGroup p, ∃ t : ℝ, ∀ x, u (γ.val.val x) = u x + t)
    (e : OpenPartialHomeomorph unitDisc M)
    (he : ∀ a ∈ e.source, p.projection a = e a)
    (y : M) (hy : y ∈ e.target) :
    connectedComponentIn ((p.projection '' levelComponent u (e.symm y)) ∩ e.target) y =
      connectedComponentIn ({w | u (e.symm w) = u (e.symm y)} ∩ e.target) y := by
  have hp (w : M) (hw : w ∈ e.target) : p.projection (e.symm w) = w :=
    (he _ (e.map_target hw)).trans (e.right_inv hw)
  let S := p.projection '' levelComponent u (e.symm y)
  let v : M → ℝ := u ∘ e.symm
  have hv : ContinuousOn v e.target := hu.comp_continuousOn e.continuousOn_symm
  have hc : (v '' (S ∩ e.target)).Countable := by
    apply (countable_coordinate_image_cover_saturation p u ht (e.symm y)).mono
    rintro t ⟨w, hw, rfl⟩
    refine ⟨e.symm w, ?_, rfl⟩
    change p.projection (e.symm w) ∈ S
    rw [hp w hw.2]
    exact hw.1
  have hys : y ∈ S ∩ e.target :=
    ⟨⟨e.symm y, mem_levelComponent u _, hp y hy⟩, hy⟩
  apply Subset.antisymm
  · apply isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hys)
    intro w hw
    have hsub := connectedComponentIn_subset (S ∩ e.target) y
    have hvw := eq_on_preconnected_of_countable_image v _
      isPreconnected_connectedComponentIn (hv.mono (hsub.trans inter_subset_right))
      (hc.mono (image_mono hsub)) hw (mem_connectedComponentIn hys)
    exact ⟨hvw, (hsub hw).2⟩
  · apply isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (show y ∈ {w | u (e.symm w) = u (e.symm y)} ∩ e.target from ⟨rfl, hy⟩))
    intro w hw
    have hwt := (connectedComponentIn_subset _ _ hw).2
    have hcont := e.continuousOn_symm.mono
      (show {w | u (e.symm w) = u (e.symm y)} ∩ e.target ⊆ e.target from inter_subset_right)
    have hm := hcont.mapsTo_connectedComponentIn (show y ∈ {w | u (e.symm w) = u (e.symm y)} ∩ e.target from ⟨rfl, hy⟩) hw
    have hl : e.symm w ∈ levelComponent u (e.symm y) := by
      apply connectedComponentIn_mono (e.symm y) (F := e.symm '' ({w | u (e.symm w) = u (e.symm y)} ∩ e.target))
        (G := {a | u a = u (e.symm y)}) ?_ hm
      rintro a ⟨b, hb, rfl⟩
      exact hb.1
    exact ⟨⟨e.symm w, hl, hp w hwt⟩, hwt⟩

end MCWDClassification
