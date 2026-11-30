module
public import MCWDClassification.SurfaceSeamCoordinateEvaluation

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology CategoryTheory CategoryTheory.Limits
namespace MCWDClassification
namespace SurfacePushoutPatch
variable {A D X P : TopCat} {f : A ⟶ D} {g : A ⟶ X}
  {r : D ⟶ P} {b : X ⟶ P}

set_option backward.isDefEq.respectTransparency false in
/-- The actual gluing chart retains the exact disk-side coordinate and
its entire source preimage on the disk. These are the data needed to
extend the prescribed cap embedding across its rim. -/
theorem exists_planar_chart_with_exact_disk_coordinate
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
    ∃ e : OpenPartialHomeomorph P ℂ,
      e.source = r '' U ∪ b '' V ∧ e.target = T ∧
      r ⁻¹' e.source = U ∧
      ∀ d : U, e (r d.val) = ((cD d : T) : ℂ) := by
  let W : Set P := r '' U ∪ b '' V
  let ec := homeomorph h hf hg hr hb U V hm TD TX hTD hTX hcover cD cX hforward hbackward
  obtain ⟨e,heS,heT,heval⟩ := exists_partial_chart_with_exact_regions
    W (isOpen h hf hg U V hm hU hV) T hT ec ⟨p,hp⟩
  refine ⟨e,heS,heT,?_,?_⟩
  · rw [heS]
    exact preimage_left h hf hg U V hm
  · intro d
    rw [heval ⟨r d.val,Or.inl ⟨d.val,d.property,rfl⟩⟩]
    exact congrArg Subtype.val
      (homeomorph_left h hf hg hr hb U V hm TD TX hTD hTX hcover cD cX hforward hbackward d)

end SurfacePushoutPatch
end MCWDClassification
#print axioms MCWDClassification.SurfacePushoutPatch.exists_planar_chart_with_exact_disk_coordinate
