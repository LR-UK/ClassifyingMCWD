module
public import MCWDClassification.RegularComplementConnectivity
public import MCWDClassification.CompactOpenImageFrontier
@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification
/-- The compact-image filling step in Bolsch's source-regularity argument.
If every target complementary sphere component meets the outside of V,
a compact open image inside V whose entire frontier lies INSIDE Omega
cannot leave Omega. The genuine outside-V witness is transported through
the complement of the image frontier; no properness is assumed. -/
theorem regular_target_compact_open_image_filling
    {Ω V O : Set ℂ}
    (hreg : ∀ x ∈ sphereComplement Ω,∃ y ∈ sphereComplement V,
      y ∈ connectedComponentIn (sphereComplement Ω) x)
    (hOo : IsOpen O) (hOk : IsCompact (closure O)) (hOV : O ⊆ V)
    (hOF : frontier O ⊆ Ω) : O ⊆ Ω := by
  intro q hqO
  by_contra hqΩ
  let e : ℂ → OnePoint ℂ := (↑)
  have himageOpen : IsOpen (e '' O) := OnePoint.isOpenMap_coe O hOo
  have hfront : frontier (e '' O) ⊆ e '' Ω := by
    exact (frontier_image_subset_image_frontier_of_compact_open hOk
      OnePoint.continuous_coe.continuousOn himageOpen).trans (image_mono hOF)
  have hqComp : (q : OnePoint ℂ) ∈ sphereComplement Ω := by
    rintro ⟨w,hw,hwq⟩
    exact hqΩ (OnePoint.coe_injective hwq ▸ hw)
  obtain ⟨y,hyV,hyComp⟩ := hreg _ hqComp
  have havoid : sphereComplement Ω ⊆ (frontier (e '' O))ᶜ := by
    intro x hx hxF
    exact hx (hfront hxF)
  have hyFrontierComp : y ∈ connectedComponentIn ((frontier (e '' O))ᶜ) (e q) :=
    connectedComponentIn_mono (e q) havoid hyComp
  have hqInt : e q ∈ interior (e '' O) :=
    himageOpen.interior_eq.symm ▸ mem_image_of_mem e hqO
  have hyImage : y ∈ e '' O := interior_subset
    (connectedComponentIn_compl_frontier_subset_interior (e '' O) hqInt hyFrontierComp)
  obtain ⟨w,hw,hwEq⟩ := hyImage
  exact hyV ⟨w,hOV hw,hwEq⟩
end MCWDClassification
