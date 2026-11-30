module
public import MCWDClassification.EmbeddingComponentImage
public import MCWDClassification.OpenComponentsComplementConnectivity
@[expose] public section
noncomputable section
open Set Function Topology
open scoped OnePoint
namespace MCWDClassification
/-- Actual components of a plane open set embedded into the one-point
sphere are OPEN in the sphere. The proof uses the original plane chart,
not a global local-connectedness assumption at infinity. -/
theorem onePoint_plane_image_components_open {D : Set ℂ} (hD : IsOpen D) :
    ∀ q ∈ (((↑) : ℂ → OnePoint ℂ) '' D),
      IsOpen (connectedComponentIn (((↑) : ℂ → OnePoint ℂ) '' D) q) := by
  rintro q ⟨a,ha,rfl⟩
  exact openEmbedding_isOpen_component_image OnePoint.isOpenEmbedding_coe hD ha

/-- The actual sphere connectivity of ONE component of an open plane set
is bounded by the sphere connectivity of the whole set. Infinity is retained
in both complements; no planar-vs-spherical component identification is
assumed, and no missing local-connectedness instance is postulated. -/
theorem sphereConnectivity_connectedComponentIn_le {D : Set ℂ} (hD : IsOpen D)
    {a : ℂ} (ha : a ∈ D) :
    sphereConnectivity (connectedComponentIn D a) ≤ sphereConnectivity D := by
  let coePlane : ℂ → OnePoint ℂ := (↑)
  have hneq : coePlane '' D ≠ univ := by
    intro heq
    have hh : (∞ : OnePoint ℂ) ∈ coePlane '' D := heq.symm ▸ mem_univ _
    simp only [coePlane,OnePoint.infty_notMem_image_coe] at hh
  have hBound := complement_component_card_le_of_open_components
    (onePoint_plane_image_components_open hD) hneq (mem_image_of_mem coePlane ha)
  have heq := embedding_image_connectedComponentIn OnePoint.isOpenEmbedding_coe.isEmbedding ha
  change ENat.card (ConnectedComponents ↥((coePlane '' connectedComponentIn D a)ᶜ)) ≤
    ENat.card (ConnectedComponents ↥((coePlane '' D)ᶜ))
  rw [heq]
  exact hBound
end MCWDClassification
