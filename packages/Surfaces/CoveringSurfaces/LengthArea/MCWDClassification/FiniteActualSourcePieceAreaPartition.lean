module
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
@[expose] public section
noncomputable section
open Set Function MeasureTheory
open scoped ENNReal BigOperators Topology
namespace MCWDClassification
/-- The ACTUAL finite connected components of an open cut complement give
a disjoint measurable partition and exact weighted integral sum. Only the
ordinary closed cut's weighted nullity is used; no area partition, graph
count, or source-piece integral identity is assumed. -/
theorem finite_open_cut_components_weighted_integral
    {C K : Set ℂ} (hC : IsOpen C) (hK : IsClosed K)
    (hfinite : (connectedComponentIn (C \ K) '' (C \ K)).Finite)
    (ρ : ℂ → ℝ≥0∞) (hzero : (∫⁻ z in K,ρ z) = 0) :
    let F := hfinite.toFinset
    (∀ D ∈ F,IsOpen D ∧ D.Nonempty ∧ D ⊆ C \ K) ∧
      (F : Set (Set ℂ)).PairwiseDisjoint id ∧ (⋃ D ∈ F,D) = C \ K ∧
      (∫⁻ z in C,ρ z) = ∑ D ∈ F,∫⁻ z in D,ρ z := by
  classical
  dsimp only
  let F := hfinite.toFinset
  have hparts (D : Set ℂ) (hD : D ∈ F) : IsOpen D ∧ D.Nonempty ∧ D ⊆ C \ K := by
    obtain ⟨x,hx,rfl⟩ := hfinite.mem_toFinset.mp hD
    exact ⟨(hC.sdiff hK).connectedComponentIn,⟨x,mem_connectedComponentIn hx⟩,connectedComponentIn_subset _ _⟩
  have hpair : (F : Set (Set ℂ)).PairwiseDisjoint id := by
    intro D hD E hE hne
    obtain ⟨x,_hx,rfl⟩ := hfinite.mem_toFinset.mp hD
    obtain ⟨y,_hy,rfl⟩ := hfinite.mem_toFinset.mp hE
    apply disjoint_left.mpr
    intro z hzD hzE
    exact hne ((connectedComponentIn_eq hzD).trans (connectedComponentIn_eq hzE).symm)
  have hcover : (⋃ D ∈ F,D) = C \ K := by
    apply Subset.antisymm
    · exact iUnion₂_subset (fun D hD => (hparts D hD).2.2)
    · intro x hx
      exact mem_iUnion₂.mpr ⟨connectedComponentIn (C \ K) x,hfinite.mem_toFinset.mpr ⟨x,hx,rfl⟩,mem_connectedComponentIn hx⟩
  have hsmall : (∫⁻ z in C ∩ K,ρ z) = 0 := le_antisymm
    ((lintegral_mono_set inter_subset_right).trans_eq hzero) bot_le
  have hremove : (∫⁻ z in C,ρ z) = ∫⁻ z in C \ K,ρ z := by
    have heq : C = (C \ K) ∪ (C ∩ K) := by ext z;simp only [mem_union,mem_sdiff,mem_inter_iff];tauto
    calc
      _ = ∫⁻ z in (C \ K) ∪ (C ∩ K),ρ z := congrArg (fun S => ∫⁻ z in S,ρ z) heq
      _ = (∫⁻ z in C \ K,ρ z)+(∫⁻ z in C ∩ K,ρ z) :=
        lintegral_union (hC.measurableSet.inter hK.measurableSet)
          (disjoint_left.mpr (fun _ hz hz' => hz.2 hz'.2))
      _ = _ := by rw [hsmall,add_zero]
  refine ⟨hparts,hpair,hcover,?_⟩
  calc
    _ = ∫⁻ z in C \ K,ρ z := hremove
    _ = ∫⁻ z in ⋃ D ∈ F,D,ρ z := congrArg (fun S => ∫⁻ z in S,ρ z) hcover.symm
    _ = _ := lintegral_biUnion_finset hpair (fun D hD => (hparts D hD).1.measurableSet) ρ
end MCWDClassification
