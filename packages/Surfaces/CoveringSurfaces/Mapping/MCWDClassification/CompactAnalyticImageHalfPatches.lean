module
public import MCWDClassification.CompactAnalyticImageLabelledHalfPatches
public import Mathlib.Data.Fintype.EquivFin
@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology
namespace MCWDClassification
/-- The labelled actual image patch, reindexed by Fin m to match the existing
compact subdivision API. Finite fibres and all target patch data are derived;
no target half-star, open edge or physical image cover is a premise. -/
theorem compact_noncritical_analytic_image_half_patch
    {f : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hf : AnalyticOnNhd ℂ f K) (hd : ∀ p ∈ K,deriv f p ≠ 0)
    (hlocal : ∀ p ∈ K,∃ (m : ℕ) (γ : Fin m → ℝ → ℂ) (A : Fin m → Set ℂ),
      (∀ i,ContinuousOn (γ i) (Icc 0 1) ∧ InjOn (γ i) (Icc 0 1) ∧
        γ i 0 = p ∧ γ i '' Icc 0 1 ⊆ K) ∧
      (∀ i,FunctionTheory.HasRegularAnalyticArcAt (A i) p) ∧
      (∀ i,∀ᶠ z in 𝓝 p,z ∈ γ i '' Icc 0 1 → z ∈ A i) ∧
      (∀ᶠ z in 𝓝 p,z ∈ K ↔ z ∈ ⋃ i,γ i '' Icc 0 1)) (y : ℂ) :
    ∃ (m : ℕ) (γ : Fin m → ℝ → ℂ) (A : Fin m → Set ℂ),
      (∀ i,ContinuousOn (γ i) (Icc 0 1) ∧ InjOn (γ i) (Icc 0 1) ∧
        γ i 0 = y ∧ γ i '' Icc 0 1 ⊆ f '' K) ∧
      (∀ i,FunctionTheory.HasRegularAnalyticArcAt (A i) y) ∧
      (∀ i,∀ᶠ z in 𝓝 y,z ∈ γ i '' Icc 0 1 → z ∈ A i) ∧
      (∀ᶠ z in 𝓝 y,z ∈ f '' K ↔ z ∈ ⋃ i,γ i '' Icc 0 1) := by
  classical
  obtain ⟨hB,q,m,δ,G,hq,hδ,hG,hδG,hgerm⟩ :=
    compact_analytic_image_labelled_half_patches hK hf hd hlocal y
  let B := K ∩ f ⁻¹' {y}
  let : Fintype B := hB.fintype
  let J := Σ p : B,Fin (m p)
  let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  refine ⟨Fintype.card J,(fun i => δ (e.symm i)),(fun i => G (e.symm i)),?_,?_,?_,?_⟩
  · intro i
    have hh := hδ (e.symm i)
    exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.trans (image_mono inter_subset_left)⟩
  · intro i
    exact hG (e.symm i)
  · intro i
    exact Filter.Eventually.of_forall (fun z hz => hδG (e.symm i) hz)
  · filter_upwards [hgerm] with z hz
    rw [hz]
    constructor
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨e i,by simpa only [e.symm_apply_apply] using hi⟩
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨e.symm i,hi⟩
end MCWDClassification
