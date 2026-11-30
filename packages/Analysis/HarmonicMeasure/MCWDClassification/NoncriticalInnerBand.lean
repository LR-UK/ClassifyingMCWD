module
public import MCWDClassification.ProperCriticalLevelSelection
public import MCWDClassification.CoordinateBandInterior

@[expose] public section
open Set Function
open scoped Topology Manifold
namespace MCWDClassification

/-- Inside a compact coordinate band, choose a smaller compact band around
an inner scalar range whose entire boundary avoids critical values of the
proper map. This is the boundary-level choice used in Proposition 5.3. -/
theorem exists_noncritical_inner_band
    {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (ho : IsOpenMap f) (hp : IsProperMap f)
    (v : N → ℝ) (hv : Continuous v) (hvo : IsOpenMap v)
    (A W C : Set N) (hA : IsCompact A) (hW : IsOpen W)
    (l a b r : ℝ) (hla : l < a) (hab : a ≤ b) (hbr : b < r)
    (hband : A = W ∩ v ⁻¹' Icc l r)
    (hCA : C ⊆ A) (hC : ∀ x ∈ C, a ≤ v x ∧ v x ≤ b) :
    ∃ (B : Set N) (c d : ℝ), IsCompact B ∧ B ⊆ A ∧ C ⊆ interior B ∧
      c < d ∧ B = W ∩ v ⁻¹' Icc c d ∧
      (∀ y ∈ frontier B, v y = c ∨ v y = d) ∧
      ∀ x, f x ∈ frontier B →
        deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0 := by
  obtain ⟨c, d, hlc, hca, hbd, hdr, hcd, hreg⟩ :=
    exists_two_levels_avoiding_proper_critical_values f hf ho hp v A hA l a b r hla hab hbr
  let B := A ∩ v ⁻¹' Icc c d
  have hBc : IsCompact B := hA.inter_right (isClosed_Icc.preimage hv)
  have hBA : B ⊆ A := inter_subset_left
  have hBw : B = W ∩ v ⁻¹' Icc c d := by
    ext y
    constructor
    · intro hy
      exact ⟨(hband ▸ hy.1).1, hy.2⟩
    · intro hy
      refine ⟨?_, hy.2⟩
      rw [hband]
      exact ⟨hy.1, le_trans hlc.le hy.2.1, le_trans hy.2.2 hdr.le⟩
  have hi := (coordinate_band_interior_and_closure v hv hvo B W hBc.isClosed hW hcd hBw).1
  have hfront : ∀ y ∈ frontier B, v y = c ∨ v y = d := by
    intro y hy
    rw [frontier, hBc.isClosed.closure_eq] at hy
    have hyB := hBw ▸ hy.1
    by_cases hc : v y = c
    · exact Or.inl hc
    by_cases hd : v y = d
    · exact Or.inr hd
    exfalso
    apply hy.2
    rw [hi]
    refine ⟨hyB.1, ?_, ?_⟩
    · have := hyB.2.1
      exact lt_of_le_of_ne this (Ne.symm hc)
    · have := hyB.2.2
      exact lt_of_le_of_ne this hd
  refine ⟨B, c, d, hBc, hBA, ?_, hcd, hBw, hfront, ?_⟩
  · intro y hy
    rw [hi]
    exact ⟨(hband ▸ hCA hy).1, lt_of_lt_of_le hca (hC y hy).1,
      lt_of_le_of_lt (hC y hy).2 hbd⟩
  · intro x hx
    apply hreg x
    · apply hBA
      exact hBc.isClosed.closure_subset (frontier_subset_closure hx)
    · exact hfront _ hx

end MCWDClassification
