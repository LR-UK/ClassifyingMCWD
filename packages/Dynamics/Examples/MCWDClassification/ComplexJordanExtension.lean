module
public import MCWDClassification.JordanPlaneNormalization
public import EremenkosConjecture.ComplexJordanNeighbourhood

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification

/-- The existing Jordan–Schoenflies extension, transported from Euclidean
plane coordinates to complex coordinates with its prescribed boundary map. -/
theorem exists_complex_jordan_extension {C D : Set ℂ}
    (hC : TauCeti.IsJordanCurve C) (hD : TauCeti.IsJordanCurve D) (v : C ≃ₜ D) :
    ∃ F : ℂ ≃ₜ ℂ, ∀ z : C, F z = v z := by
  let e := EremenkosConjecture.complexPlaneHomeomorph
  let eC := e.isEmbedding.homeomorphImage C
  let eD := e.isEmbedding.homeomorphImage D
  let v' := eC.symm.trans (v.trans eD)
  obtain ⟨F, hF⟩ := Schoenflies.jordan_schoenflies_of_homeomorph
    (schoenflies_jordan_of_tauCeti (hC.image e.continuous.continuousOn e.injective.injOn))
    (schoenflies_jordan_of_tauCeti (hD.image e.continuous.continuousOn e.injective.injOn)) v'
  refine ⟨e.trans (F.trans e.symm), ?_⟩
  intro z
  have H := hF (eC z)
  simp only [v', Homeomorph.trans_apply, Homeomorph.symm_apply_apply] at H
  change F (e z) = e (v z) at H
  change e.symm (F (e z)) = (v z : ℂ)
  rw [H, e.symm_apply_apply]

end MCWDClassification
