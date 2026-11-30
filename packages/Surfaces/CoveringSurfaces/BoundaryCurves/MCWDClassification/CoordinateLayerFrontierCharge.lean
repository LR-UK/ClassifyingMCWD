module
public import MCWDClassification.CoordinateSignedBranchMass
@[expose] public section
noncomputable section
open Set
open scoped Topology
namespace MCWDClassification
/-- Actual signed coordinate sheet counts force any canonical frontier
through the common edge to omit its central value. Thus a frontier-selected
AND occupied signed bank satisfies the missing-bank predicate charged by
the named-branch mass identity; no frontier/base implication is assumed. -/
theorem coordinate_layer_frontier_excludes_central_value
    (e : OpenPartialHomeomorph ℂ ℂ) (v : ℂ → ℕ∞)
    (base neg pos level : ℕ∞) (V Ω : Set ℂ) (hV : IsOpen V) (hΩ : IsOpen Ω)
    (hneg : ∀ w ∈ V,(e w).re < 0 → v w = neg)
    (hpos : ∀ w ∈ V,0 < (e w).re → v w = pos)
    (hzero : ∀ w ∈ V,(e w).re = 0 → v w = base)
    (hbn : base ≤ neg) (hbp : base ≤ pos)
    {p : ℂ} (hpV : p ∈ V) (hpΩ : p ∈ Ω)
    (hpfront : p ∈ frontier (Ω ∩ {w | level ≤ v w})) : ¬ level ≤ base := by
  intro hb
  have hsub : V ∩ Ω ⊆ Ω ∩ {w | level ≤ v w} := by
    intro w hw
    refine ⟨hw.2,?_⟩
    rcases lt_trichotomy (e w).re 0 with hn | hz | hp
    · simpa only [mem_ofPred_eq,hneg w hw.1 hn] using hb.trans hbn
    · simpa only [mem_ofPred_eq,hzero w hw.1 hz] using hb
    · simpa only [mem_ofPred_eq,hpos w hw.1 hp] using hb.trans hbp
  have hpInt : p ∈ interior (Ω ∩ {w | level ≤ v w}) :=
    interior_mono hsub ((hV.inter hΩ).interior_eq.symm ▸ ⟨hpV,hpΩ⟩)
  rw [frontier] at hpfront
  exact hpfront.2 hpInt
end MCWDClassification
