module
public import MCWDClassification.SurfacePushoutSeamCoordinates

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology CategoryTheory CategoryTheory.Limits
namespace MCWDClassification
namespace SurfacePushoutPatch
variable {A D X P : TopCat} {f : A ⟶ D} {g : A ⟶ X}
  {r : D ⟶ P} {b : X ⟶ P}

/-- Matching coordinates on two relatively closed halves construct an
actual complex topological chart on the original glued neighbourhood.
All matching conditions refer to the supplied side coordinates, rather
than assuming a manifold structure on the glued space. -/
theorem exists_planar_chart
    (h : IsPushout f g r b) (hf : Injective f) (hg : Injective g)
    (hr : IsClosedEmbedding r) (hb : IsClosedEmbedding b)
    (U : Set D) (V : Set X) (hm : f ⁻¹' U = g ⁻¹' V)
    (hU : IsOpen U) (hV : IsOpen V)
    (T : Set ℂ) (hT : IsOpen T)
    (TD TX : Set T) (hTD : IsClosed TD) (hTX : IsClosed TX)
    (hcover : TD ∪ TX = univ)
    (cD : U ≃ₜ TD) (cX : V ≃ₜ TX)
    (hforward : ∀ d : U, ∀ x : V,
      r d.val = b x.val → (cD d : T) = cX x)
    (hbackward : ∀ d : U, ∀ x : V,
      (cD d : T) = cX x → r d.val = b x.val)
    (p : P) (hp : p ∈ r '' U ∪ b '' V) :
    ∃ e : OpenPartialHomeomorph P ℂ, p ∈ e.source := by
  let ec := homeomorph h hf hg hr hb U V hm TD TX hTD hTX hcover cD cX hforward hbackward
  obtain ⟨e,he,_⟩ := exists_partial_chart_of_open_region_homeomorph
    (isOpen h hf hg U V hm hU hV) hT ec hp
  exact ⟨e,he⟩

end SurfacePushoutPatch
end MCWDClassification
#print axioms MCWDClassification.SurfacePushoutPatch.exists_planar_chart
