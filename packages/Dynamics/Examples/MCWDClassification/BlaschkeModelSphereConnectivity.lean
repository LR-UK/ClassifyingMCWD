module
public import MCWDClassification.BlaschkeModelComplementaryHoles
public import MCWDClassification.IsolatedCompactComponent
public import Mathlib.Topology.Compactification.OnePoint.Basic

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification.ModelInfiniteHoleData

/-- Infinitely many compact isolated holes remain separate complementary
components after any open embedding into a Hausdorff space. This records
exactly the component witnesses needed before and after realisation. -/
theorem infinite_embedded_complement_components (D : ModelInfiniteHoleData) (n : ℕ)
    {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (f : ℂ → Y) (hf : Topology.IsOpenEmbedding f) :
    Infinite (ConnectedComponents ↥((f '' D.domain n)ᶜ : Set Y)) := by
  classical
  let H := D.deletedHoles n
  let ι := f
  let V := (ι '' D.domain n)ᶜ
  let x : H → ℂ := fun A => (D.deletedHole_disc A.property).nonempty.choose
  have hx : ∀ A : H, x A ∈ (A : Set ℂ) :=
    fun A => (D.deletedHole_disc A.property).nonempty.choose_spec
  have hdis : ∀ A : H, Disjoint (A : Set ℂ) (D.domain n) := by
    intro A
    exact disjoint_left.mpr (fun z hz hzU => D.deletedHole_subset_compl_domain A.property hz hzU)
  have hcomp : ∀ A : H, connectedComponentIn V (ι (x A)) = ι '' (A : Set ℂ) := by
    intro A
    exact connectedComponentIn_compl_image_of_isolated_compact ι hf
      (D.deletedHole_disc A.property).isCompact (D.deletedHole_disc A.property).isConnected.isPreconnected
      (hdis A) (D.isOpen_domain_union_deletedHole A.property) (hx A)
  let p : H → V := fun A => ⟨ι (x A), by
    rintro ⟨z, hz, heq⟩
    have he : z = x A := hf.injective heq
    exact D.deletedHole_subset_compl_domain A.property (hx A) (he ▸ hz)⟩
  let f : H → ConnectedComponents V := fun A => ConnectedComponents.mk (p A)
  have hi : Injective f := by
    intro A B h
    have he := ConnectedComponents.coe_eq_coe.mp h
    have him : ι '' (A : Set ℂ) = ι '' (B : Set ℂ) := by
      calc
        ι '' (A : Set ℂ) = connectedComponentIn V (ι (x A)) := (hcomp A).symm
        _ = Subtype.val '' connectedComponent (p A) := connectedComponentIn_eq_image (p A).property
        _ = Subtype.val '' connectedComponent (p B) := congrArg (fun K => Subtype.val '' K) he
        _ = connectedComponentIn V (ι (x B)) := (connectedComponentIn_eq_image (p B).property).symm
        _ = ι '' (B : Set ℂ) := hcomp B
    apply Subtype.ext
    apply Subset.antisymm
    · intro z hz
      obtain ⟨w, hw, he⟩ := him.subset ⟨z, hz, rfl⟩
      have he' : w = z := hf.injective he
      exact he' ▸ hw
    · intro z hz
      obtain ⟨w, hw, he⟩ := him.symm.subset ⟨z, hz, rfl⟩
      have he' : w = z := hf.injective he
      exact he' ▸ hw
  let : Infinite H := Set.infinite_coe_iff.mpr (D.deletedHoles_infinite n)
  exact Infinite.of_injective f hi

/-- The traditional sphere formulation of infinite connectivity for the
actual source model domains. -/
theorem infinite_sphere_complement_components (D : ModelInfiniteHoleData) (n : ℕ) :
    Infinite (ConnectedComponents ↥((((↑) : ℂ → OnePoint ℂ) '' D.domain n)ᶜ :
      Set (OnePoint ℂ))) :=
  D.infinite_embedded_complement_components n ((↑) : ℂ → OnePoint ℂ)
    OnePoint.isOpenEmbedding_coe

end MCWDClassification.ModelInfiniteHoleData
