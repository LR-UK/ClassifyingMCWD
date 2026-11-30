module
public import MCWDClassification.RegularTargetCompactImageFilling
@[expose] public section
noncomputable section
open Set Function Topology
namespace MCWDClassification
/-- Compact source filling for a genuine continuous open map over a regular
target. The image-frontier inclusion and compact image are DERIVED from the
source, so properness or a source-hole regularity conclusion is not assumed. -/
theorem regular_target_open_map_compact_source_filling
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ)
    (hm : MapsTo f U V) (hf : ContinuousOn f U)
    (ho : IsOpenMap (fun z : U => f z)) {Ω A : Set ℂ}
    (hreg : ∀ x ∈ sphereComplement Ω,∃ y ∈ sphereComplement (V : Set ℂ),
      y ∈ connectedComponentIn (sphereComplement Ω) x)
    (hAo : IsOpen A) (hAk : IsCompact (closure A)) (hAU : closure A ⊆ U)
    (hAF : MapsTo f (frontier A) Ω) : MapsTo f (closure A) Ω := by
  let O := f '' A
  let g : U → ℂ := fun z => f z
  have hOeq : O = g '' ((Subtype.val : U → ℂ) ⁻¹' A) := by
    apply Subset.antisymm
    · rintro y ⟨x,hx,rfl⟩
      exact ⟨⟨x,hAU (subset_closure hx)⟩,hx,rfl⟩
    · rintro y ⟨x,hx,rfl⟩
      exact ⟨x,hx,rfl⟩
  have hOo : IsOpen O := by
    rw [hOeq]
    exact ho _ (hAo.preimage continuous_subtype_val)
  have hOcl : closure O ⊆ f '' closure A :=
    closure_image_subset_image_closure_of_compact hAk (hf.mono hAU)
  have hOk : IsCompact (closure O) :=
    (hAk.image_of_continuousOn (hf.mono hAU)).of_isClosed_subset isClosed_closure hOcl
  have hOV : O ⊆ (V : Set ℂ) := by
    rintro y ⟨x,hx,rfl⟩
    exact hm (hAU (subset_closure hx))
  have hOF : frontier O ⊆ Ω :=
    (frontier_image_subset_image_frontier_of_compact_open hAk (hf.mono hAU) hOo).trans
      (fun y hy => by obtain ⟨x,hx,rfl⟩ := hy;exact hAF hx)
  have hOΩ := regular_target_compact_open_image_filling hreg hOo hOk hOV hOF
  intro x hx
  rw [closure_eq_self_union_frontier] at hx
  rcases hx with hx | hx
  · exact hOΩ ⟨x,hx,rfl⟩
  · exact hAF hx
end MCWDClassification
