module
public import MCWDClassification.PolygonalArcComplexVertexData
@[expose] public section
noncomputable section
open Set Function Schoenflies unitInterval
namespace MCWDClassification

/-- Reuse native PolyArc realization to parametrize the SAME original
polygonal carrier in the original complex coordinates, keeping both ends. -/
theorem preArc_complex_unit_embedding {m : ℕ} (B : PreArc m) :
    let H := EremenkosConjecture.complexPlaneHomeomorph
    ∃ γ : ℝ → ℂ,ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧
      γ '' Icc 0 1 = H ⁻¹' B.carrier ∧ γ 0 = H.symm (B.vertex 0) ∧
      γ 1 = H.symm (B.vertex (m+1)) := by
  let H := EremenkosConjecture.complexPlaneHomeomorph
  obtain ⟨k,D,hcar,hzero,hlast⟩ := PreArc.exists_polyArc m B
  obtain ⟨δ,hc,hi,himage,h0,h1⟩ := D.isArcBetween_carrier
  let γ : ℝ → ℂ := fun t => H.symm (δ t)
  refine ⟨γ,H.symm.continuous.comp_continuousOn hc,
    fun s hs t ht h => hi hs ht (H.symm.injective h),?_,?_,?_⟩
  · change (H.symm ∘ δ) '' Icc 0 1 = H ⁻¹' B.carrier
    rw [image_comp,himage,hcar]
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      simpa only [mem_preimage,H.apply_symm_apply] using hw
    · intro hz
      exact ⟨H z,hz,H.symm_apply_apply z⟩
  · change H.symm (δ 0) = _
    rw [h0,hzero]
  · change H.symm (δ 1) = _
    rw [h1,hlast]
end MCWDClassification
