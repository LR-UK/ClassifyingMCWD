module
public import MCWDClassification.SurfacePushoutOpenPatches
public import MCWDClassification.ClosedHalfSpaceCharts

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology CategoryTheory CategoryTheory.Limits
namespace MCWDClassification
namespace SurfacePushoutPatch
variable {A D X P : TopCat} {f : A ⟶ D} {g : A ⟶ X}
  {r : D ⟶ P} {b : X ⟶ P}

/-- The original left-hand patch is relatively closed in the open
gluing neighbourhood. The original patch itself need not be globally closed. -/
theorem isClosed_left_piece
    (h : IsPushout f g r b) (hf : Injective f) (hg : Injective g)
    (hr : IsClosedEmbedding r)
    (U : Set D) (V : Set X) (hm : f ⁻¹' U = g ⁻¹' V) :
    IsClosed {p : (r '' U ∪ b '' V : Set P) | p.val ∈ r '' U} := by
  have he : {p : (r '' U ∪ b '' V : Set P) | p.val ∈ r '' U} =
      Subtype.val ⁻¹' range r := by
    ext p
    change p.val ∈ r '' U ↔ p.val ∈ range r
    exact (Set.ext_iff.mp (left_piece_eq_range h hf hg U V hm) p.val).trans
      (and_iff_right p.property)
  rw [he]
  exact hr.isClosed_range.preimage continuous_subtype_val

/-- The other patch is likewise relatively closed at the seam. -/
theorem isClosed_right_piece
    (h : IsPushout f g r b) (hf : Injective f) (hg : Injective g)
    (hb : IsClosedEmbedding b)
    (U : Set D) (V : Set X) (hm : f ⁻¹' U = g ⁻¹' V) :
    IsClosed {p : (r '' U ∪ b '' V : Set P) | p.val ∈ b '' V} := by
  have he : {p : (r '' U ∪ b '' V : Set P) | p.val ∈ b '' V} =
      Subtype.val ⁻¹' range b := by
    ext p
    change p.val ∈ b '' V ↔ p.val ∈ range b
    exact (Set.ext_iff.mp (right_piece_eq_range h hf hg U V hm) p.val).trans
      (and_iff_right p.property)
  rw [he]
  exact hb.isClosed_range.preimage continuous_subtype_val

/-- Glue matching coordinates on the two actual sides of a pushout
patch. Forward agreement and the exact inverse overlap are supplied by
the local boundary coordinates; no chart or manifold on the pushout is
assumed. The target may itself be an open rectangle in the plane. -/
def homeomorph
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
      (cD d : Y) = cX x → r d.val = b x.val) :
    (r '' U ∪ b '' V : Set P) ≃ₜ Y := by
  let W : Set P := r '' U ∪ b '' V
  let S0 : Set W := {p | p.val ∈ r '' U}
  let S1 : Set W := {p | p.val ∈ b '' V}
  let ed : U ≃ₜ S0 :=
    embeddedPatchHomeomorph r hr.isEmbedding U W (fun _ hx => Or.inl hx)
  let ex : V ≃ₜ S1 :=
    embeddedPatchHomeomorph b hb.isEmbedding V W (fun _ hx => Or.inr hx)
  let e0 : S0 ≃ₜ TD := ed.symm.trans cD
  let e1 : S1 ≃ₜ TX := ex.symm.trans cX
  have hs0 : IsClosed S0 := isClosed_left_piece h hf hg hr U V hm
  have hs1 : IsClosed S1 := isClosed_right_piece h hf hg hb U V hm
  have hscover : S0 ∪ S1 = univ := by
    ext p
    exact iff_true_intro p.property
  have hfor : ∀ p (hp0 : p ∈ S0) (hp1 : p ∈ S1),
      (e0 ⟨p,hp0⟩ : Y) = e1 ⟨p,hp1⟩ := by
    intro p hp0 hp1
    let d := ed.symm ⟨p,hp0⟩
    let x := ex.symm ⟨p,hp1⟩
    have hd : r d.val = p.val :=
      congrArg (fun z : S0 => z.val.val) (ed.apply_symm_apply ⟨p,hp0⟩)
    have hx : b x.val = p.val :=
      congrArg (fun z : S1 => z.val.val) (ex.apply_symm_apply ⟨p,hp1⟩)
    exact hforward d x (hd.trans hx.symm)
  have hback : ∀ y (hy0 : y ∈ TD) (hy1 : y ∈ TX),
      (e0.symm ⟨y,hy0⟩ : W) = e1.symm ⟨y,hy1⟩ := by
    intro y hy0 hy1
    let d := cD.symm ⟨y,hy0⟩
    let x := cX.symm ⟨y,hy1⟩
    have hd : (cD d : Y) = y :=
      congrArg Subtype.val (cD.apply_symm_apply ⟨y,hy0⟩)
    have hx : (cX x : Y) = y :=
      congrArg Subtype.val (cX.apply_symm_apply ⟨y,hy1⟩)
    apply Subtype.ext
    exact hbackward d x (hd.trans hx.symm)
  let e := Schoenflies.ClosedCoverHomeomorph.glue hs0 hs1 hTD hTX e0 e1 hfor hback
  exact ((Homeomorph.Set.univ W).symm.trans (Homeomorph.setCongr hscover.symm)).trans
    (e.trans ((Homeomorph.setCongr hcover).trans (Homeomorph.Set.univ Y)))

end SurfacePushoutPatch
end MCWDClassification
#print axioms MCWDClassification.SurfacePushoutPatch.isClosed_left_piece
#print axioms MCWDClassification.SurfacePushoutPatch.isClosed_right_piece
#print axioms MCWDClassification.SurfacePushoutPatch.homeomorph
