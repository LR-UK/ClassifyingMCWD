module
public import MCWDClassification.CompactAnalyticImageHalfPatches
public import MCWDClassification.CompactAxisAnalyticArcSubdivision
@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology
namespace MCWDClassification
/-- Compact noncritical analytic images of actual source half-patch carriers
have a GLOBAL finite physical open/closed edge subdivision with retained analytic ambient parameters. All prescribed
image vertices are retained; source geometry, not target graph data, is input. -/
theorem compact_noncritical_analytic_image_axis_subdivision
    {f : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hf : AnalyticOnNhd ℂ f K) (hd : ∀ p ∈ K,deriv f p ≠ 0)
    (hlocal : ∀ p ∈ K,∃ (m : ℕ) (γ : Fin m → ℝ → ℂ) (A : Fin m → Set ℂ),
      (∀ i,ContinuousOn (γ i) (Icc 0 1) ∧ InjOn (γ i) (Icc 0 1) ∧
        γ i 0 = p ∧ γ i '' Icc 0 1 ⊆ K) ∧
      (∀ i,FunctionTheory.HasRegularAnalyticArcAt (A i) p) ∧
      (∀ i,∀ᶠ z in 𝓝 p,z ∈ γ i '' Icc 0 1 → z ∈ A i) ∧
      (∀ᶠ z in 𝓝 p,z ∈ K ↔ z ∈ ⋃ i,γ i '' Icc 0 1))
    (W : Finset (f '' K)) :
    ∃ (V : Finset (f '' K)) (F : Finset (Set (f '' K))),W ⊆ V ∧ (⋃ A ∈ F,A) = univ ∧
      (∀ A ∈ F,IsCompact A ∧ IsClosed A ∧ IsOpen (A \ (V : Set (f '' K))) ∧
        IsPreconnected (A \ (V : Set (f '' K))) ∧ closure (A \ (V : Set (f '' K))) = A ∧
        Disjoint (A \ (V : Set (f '' K))) (V : Set (f '' K)) ∧ frontier (A \ (V : Set (f '' K))) ⊆ (V : Set (f '' K)) ∧
        ∃ (δ : ℝ → (f '' K)) (a b : ℝ),a < b ∧ ContinuousOn δ (Icc a b) ∧ InjOn δ (Icc a b) ∧
          A = δ '' Icc a b ∧ A \ (V : Set (f '' K)) = δ '' Ioo a b ∧
          frontier (A \ (V : Set (f '' K))) = {δ a,δ b} ∧
          δ a ≠ δ b ∧ δ a ∈ V ∧ δ b ∈ V ∧
          ∃ β : ℝ → ℂ,AnalyticOnNhd ℝ β (Icc a b) ∧
            (∀ t ∈ Icc a b,deriv β t ≠ 0) ∧ (∀ t ∈ Icc a b,β t = (δ t : ℂ)) ∧
          ∃ (e : OpenPartialHomeomorph ℂ ℂ) (d : ℝ),
            AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧ d ≠ 0 ∧
            (∀ t ∈ Icc a b,(((d*t : ℝ) : ℂ)*Complex.I) ∈ e.target) ∧
            ∀ t : ℝ,β t = e.symm (((d*t : ℝ) : ℂ)*Complex.I)) ∧
      ∀ A ∈ F,∀ B ∈ F,A ≠ B → Disjoint (A \ (V : Set (f '' K))) (B \ (V : Set (f '' K))) ∧
        A ∩ B ⊆ (V : Set (f '' K)) := by
  let : CompactSpace (f '' K) := isCompact_iff_compactSpace.mp (hK.image_of_continuousOn hf.continuousOn)
  apply compact_local_analytic_axis_arc_subdivision (f '' K) ?_ W
  intro y
  obtain ⟨m,γ,A,hγ,hA,hextend,hgerm⟩ := compact_noncritical_analytic_image_half_patch hK hf hd hlocal y.val
  exact finite_analytic_extended_half_germs_axis_arc_patch (f '' K) γ A y.val y.property
    (fun i => (hγ i).1) (fun i => (hγ i).2.1) (fun i => (hγ i).2.2.1)
    (fun i => (hγ i).2.2.2) hA hextend hgerm
end MCWDClassification
