module
public import MCWDClassification.TranslationExponentialTopology
public import MCWDClassification.TranslationExponentialImage

@[expose] public section
open Set Function Topology
noncomputable section
namespace MCWDClassification

/-- The exponential restricted to an open domain and its exact image is a
quotient map, with the inherited topologies on both domains. -/
theorem translationExp_domain_isQuotientMap (t : ℝ) (ht : t ≠ 0)
    (Ω A : Set ℂ) (hΩ : IsOpen Ω) (him : translationExp t '' Ω = A) :
    ∃ g : C(Ω, A), (∀ z : Ω, (g z : ℂ) = translationExp t z) ∧ IsQuotientMap g := by
  have hm (z : Ω) : translationExp t z ∈ A := by
    rw [← him]
    exact ⟨z, z.property, rfl⟩
  let g : C(Ω, A) := ⟨fun z => ⟨translationExp t z, hm z⟩,
    ((continuous_translationExp t).comp continuous_subtype_val).subtype_mk _⟩
  have hopen : IsOpenMap (fun z : Ω => translationExp t z) :=
    (isOpenMap_translationExp t ht).comp hΩ.isOpenEmbedding_subtypeVal.isOpenMap
  have hsurj : Surjective g := by
    intro y
    have hy : y.val ∈ translationExp t '' Ω := by rw [him]; exact y.property
    obtain ⟨z, hz, he⟩ := hy
    exact ⟨⟨z, hz⟩, Subtype.ext he⟩
  exact ⟨g, fun _ => rfl, (hopen.codRestrict hm).isQuotientMap g.continuous hsurj⟩

end MCWDClassification
