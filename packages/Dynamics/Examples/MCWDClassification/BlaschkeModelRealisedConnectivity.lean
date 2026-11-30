module
public import MCWDClassification.BlaschkeModelRealisedComponents
public import MCWDClassification.BlaschkeModelSphereConnectivity

@[expose] public section
open Set Function
namespace MCWDClassification.BlaschkeModelRealisation
variable {D : ModelInfiniteHoleData}

/-- The actual realised wandering Fatou domains are infinitely connected
on the sphere. The compact persistent holes supply separate complementary
components after both the coordinate change and the inclusion into the sphere. -/
theorem infinite_sphere_complement_components (R : BlaschkeModelRealisation D) (n : ℕ) :
    Infinite (ConnectedComponents ↥((((↑) : ℂ → OnePoint ℂ) '' R.domain n)ᶜ :
      Set (OnePoint ℂ))) := by
  let f : ℂ → OnePoint ℂ := fun z => (R.coordinate (modelTranslation n z) : OnePoint ℂ)
  have hf : Topology.IsOpenEmbedding f := OnePoint.isOpenEmbedding_coe.comp
    (R.coordinate.isOpenEmbedding.comp (modelTranslation n).isOpenEmbedding)
  have heq : ((↑) : ℂ → OnePoint ℂ) '' R.domain n = f '' D.domain n := by
    simp only [domain, ModelInfiniteHoleData.translatedDomain, image_image, f]
  rw [heq]
  exact D.infinite_embedded_complement_components n f hf

end MCWDClassification.BlaschkeModelRealisation
