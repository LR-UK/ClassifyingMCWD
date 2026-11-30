module
public import MCWDClassification.RegularBandPullback
public import MCWDClassification.NoncriticalInnerBand

@[expose] public section
open Set Function
open scoped Topology Manifold
namespace MCWDClassification

/-- Choose the two noncritical boundary levels before pulling back the band,
as in the separating-leaf construction in Proposition 5.3. -/
theorem exists_selected_regular_band_pullback
    {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [T2Space M]
    [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (ho : IsOpenMap f) (hp : IsProperMap f)
    (u : M → ℝ) (v : N → ℝ) (hv : Continuous v) (hvo : IsOpenMap v)
    (hrec : ∀ x, u x = v (f x))
    (A W C : Set N) (hA : IsCompact A) (hW : IsOpen W)
    (l a b r : ℝ) (hla : l < a) (hab : a ≤ b) (hbr : b < r)
    (hband : A = W ∩ v ⁻¹' Icc l r)
    (hCA : C ⊆ A) (hC : ∀ y ∈ C, a ≤ v y ∧ v y ≤ b)
    (hsat : ∀ y ∈ A, levelComponent v y ⊆ A)
    (hh : ∀ x ∈ f ⁻¹' A, RiemannDynamics.MHarmonicAt u x)
    (hvh : ∀ y ∈ A, RiemannDynamics.MHarmonicAt v y)
    (hvr : ∀ y ∈ A,
      fderiv ℝ (v ∘ (chartAt ℂ y).symm) (chartAt ℂ y y) ≠ 0) :
    ∃ (B : Set N) (c d : ℝ), B ⊆ A ∧ IsCompact (f ⁻¹' B) ∧
      f ⁻¹' C ⊆ interior (f ⁻¹' B) ∧
      (∀ x ∈ frontier (f ⁻¹' B),
        fderiv ℝ (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0) ∧
      ∃ (s : Finset ↥(frontier (f ⁻¹' B) ∩ {x | u x = c}))
        (t : Finset ↥(frontier (f ⁻¹' B) ∩ {x | u x = d})),
        frontier (f ⁻¹' B) = (⋃ x ∈ s, levelComponent u x.val) ∪
          (⋃ x ∈ t, levelComponent u x.val) := by
  obtain ⟨B, c, d, hB, hBA, hCB, hcd, hBw, _, hd⟩ :=
    exists_noncritical_inner_band f hf ho hp v hv hvo A W C hA hW
      l a b r hla hab hbr hband hCA hC
  have hfront : frontier B ⊆ A :=
    (frontier_subset_closure.trans hB.isClosed.closure_subset).trans hBA
  have hsatB : ∀ y ∈ B, levelComponent v y ⊆ B := by
    intro y hy z hz
    have hzA := hsat y (hBA hy) hz
    have hy' := hBw ▸ hy
    rw [hBw]
    refine ⟨(hband ▸ hzA).1, ?_⟩
    change c ≤ v z ∧ v z ≤ d
    rw [levelComponent_subset v y hz]
    exact hy'.2
  obtain ⟨hc, hr, hs⟩ := proper_regular_band_pullback f hf ho hp u v hv hvo
    hrec B W hB hW c d hcd hBw hsatB
    (fun x hx => hh x (hfront hx))
    (fun y hy => hvh y (hfront hy))
    (fun y hy => hvr y (hfront hy)) hd
  refine ⟨B, c, d, hBA, hc, ?_, hr, hs⟩
  intro x hx
  rw [← ho.preimage_interior_eq_interior_preimage hf.continuous B]
  exact hCB hx

end MCWDClassification
