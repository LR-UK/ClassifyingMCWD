module
public import MCWDClassification.SurfacePushoutSeamCoordinates
public import MCWDClassification.SurfaceExactOpenRegionCharts

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology CategoryTheory CategoryTheory.Limits
namespace MCWDClassification
namespace SurfacePushoutPatch
variable {A D X P : TopCat} {f : A ⟶ D} {g : A ⟶ X}
  {r : D ⟶ P} {b : X ⟶ P}

set_option backward.isDefEq.respectTransparency false in
/-- On the actual disk-side patch, the glued coordinate retains the
specified disk coordinate exactly. This exports data from the previously
checked gluing construction for the later cap displacement comparison. -/
theorem homeomorph_left
    {Y : Type*} [TopologicalSpace Y]
    (h : IsPushout f g r b) (hf : Injective f) (hg : Injective g)
    (hr : IsClosedEmbedding r) (hb : IsClosedEmbedding b)
    (U : Set D) (V : Set X) (hm : f ⁻¹' U = g ⁻¹' V)
    (TD TX : Set Y) (hTD : IsClosed TD) (hTX : IsClosed TX)
    (hcover : TD ∪ TX = univ)
    (cD : U ≃ₜ TD) (cX : V ≃ₜ TX)
    (hforward : ∀ d : U, ∀ x : V,
      r d.val = b x.val → (cD d : Y) = cX x)
    (hbackward : ∀ d : U, ∀ x : V,
      (cD d : Y) = cX x → r d.val = b x.val)
    (d : U) :
    homeomorph h hf hg hr hb U V hm TD TX hTD hTX hcover cD cX hforward hbackward
      ⟨r d.val,Or.inl ⟨d.val,d.property,rfl⟩⟩ = (cD d : Y) := by
  classical
  unfold homeomorph
  dsimp only [Homeomorph.trans_apply]
  change (↑((Schoenflies.ClosedCoverHomeomorph.glue
    (t₀ := TD) (t₁ := TX) _ _ hTD hTX _ _ _ _) _) : Y) = (cD d : Y)
  rw [Schoenflies.ClosedCoverHomeomorph.coe_glue_apply_of_mem_left]
  · change (cD ((embeddedPatchHomeomorph r hr.isEmbedding U
      (r '' U ∪ b '' V) (fun _ hx => Or.inl hx)).symm
        (embeddedPatchHomeomorph r hr.isEmbedding U
          (r '' U ∪ b '' V) (fun _ hx => Or.inl hx) d)) : Y) = (cD d : Y)
    rw [Homeomorph.symm_apply_apply]

end SurfacePushoutPatch
end MCWDClassification
#print axioms MCWDClassification.SurfacePushoutPatch.homeomorph_left
