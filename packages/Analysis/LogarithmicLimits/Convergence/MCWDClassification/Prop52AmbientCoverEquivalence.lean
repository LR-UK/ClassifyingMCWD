module
public import MCWDClassification.Prop52BasedCoverComponentEquivalence
public import TauCeti.Analysis.Complex.Conformal.Biholomorph

/-! Ambient complex-domain form of a constructed typed biholomorphism.
This adapter exposes the maps on ordinary complex open sets for kernel
convergence; the homeomorphism itself is constructed by covering lifts. -/
@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification

/-- Turn the actual typed homeomorphism into a biholomorphic open partial
homeomorphism with the EXACT source and target domains. -/
theorem exists_ambient_biholomorph_of_open_homeomorph
    (T B : TopologicalSpace.Opens ℂ) (e : T ≃ₜ B) (φ : ℂ → ℂ)
    (hφ : DifferentiableOn ℂ φ T) (hread : ∀ x : T, (e x : ℂ) = φ x) :
    ∃ q : OpenPartialHomeomorph ℂ ℂ,
      q.source = T ∧ q.target = B ∧
      DifferentiableOn ℂ q q.source ∧ DifferentiableOn ℂ q.symm q.target ∧
      (q : ℂ → ℂ) = φ := by
  have hi : InjOn φ (T : Set ℂ) := by
    intro x hx y hy hxy
    have hexy : e ⟨x,hx⟩ = e ⟨y,hy⟩ := by
      apply Subtype.ext
      exact (hread ⟨x,hx⟩).trans (hxy.trans (hread ⟨y,hy⟩).symm)
    exact congrArg Subtype.val (e.injective hexy)
  have himage : φ '' (T : Set ℂ) = B := by
    apply Subset.antisymm
    · rintro z ⟨x,hx,rfl⟩
      rw [← hread ⟨x,hx⟩]
      exact (e ⟨x,hx⟩).2
    · intro y hy
      obtain ⟨x,hx⟩ := e.surjective ⟨y,hy⟩
      refine ⟨x,x.2,?_⟩
      exact (hread x).symm.trans (congrArg Subtype.val hx)
  let q := hφ.toOpenPartialHomeomorph T.isOpen hi
  have hqs : q.source = T := DifferentiableOn.toOpenPartialHomeomorph_source _ _ _
  have hqt : q.target = B :=
    (DifferentiableOn.toOpenPartialHomeomorph_target _ _ _).trans himage
  have hqf : (q : ℂ → ℂ) = φ := DifferentiableOn.toOpenPartialHomeomorph_coe _ _ _
  have hqd : DifferentiableOn ℂ q q.source := by rw [hqf,hqs]; exact hφ
  exact ⟨q,hqs,hqt,hqd,TauCeti.OpenPartialHomeomorph.differentiableOn_symm hqd,hqf⟩

end MCWDClassification

