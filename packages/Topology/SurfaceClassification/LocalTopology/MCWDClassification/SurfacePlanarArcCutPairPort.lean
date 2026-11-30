module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
/- Selected original Regions declarations, pinned
qinz1yang/differential-geometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Apache-2.0; selected statements and proof bodies unchanged. -/
public import Schoenflies.FaceCyclesProof
public import Schoenflies.GeneralCrosscut
@[expose] public section
noncomputable section
open Set Topology
namespace DifferentialGeometry.Topology.PlanarJordan


theorem eq_or_eq_of_isArcBetween_subset_isCutPair {J A B C : Set Schoenflies.Plane}
    {p q : Schoenflies.Plane} (hcut : Schoenflies.IsCutPair J p q B C)
    (hA : Schoenflies.IsArcBetween A p q) (hAJ : A ⊆ J) : A = B ∨ A = C := by
  have hsub : A \ {p, q} ⊆ Bᶜ ∪ Cᶜ := by
    intro z hz
    by_cases hzB : z ∈ B
    · exact Or.inr fun hzC => hz.2 (hcut.inter_eq.subset ⟨hzB, hzC⟩)
    · exact Or.inl hzB
  have hnone : ¬ ((A \ {p, q}) ∩ (Bᶜ ∩ Cᶜ)).Nonempty := by
    rintro ⟨z, hz, hzB, hzC⟩
    exact (hcut.union_eq.symm.subset (hAJ hz.1)).elim hzB hzC
  have hends : ∀ D : Set Schoenflies.Plane, p ∈ D → q ∈ D →
      A \ {p, q} ⊆ D → A ⊆ D := by
    intro D hpD hqD hD z hz
    by_cases hzp : z ∈ ({p, q} : Set Schoenflies.Plane)
    · rcases hzp with rfl | rfl
      · exact hpD
      · exact hqD
    · exact hD ⟨hz, hzp⟩
  by_cases hmeet : ((A \ {p, q}) ∩ Bᶜ).Nonempty
  · refine Or.inr (hcut.snd.eq_of_subset hA
      (hends C hcut.snd.left_mem hcut.snd.right_mem fun z hz => ?_))
    by_contra hzC
    exact hnone (hA.isPreconnected_diff _ _ hcut.fst.isArc.isClosed.isOpen_compl
      hcut.snd.isArc.isClosed.isOpen_compl hsub hmeet ⟨z, hz, hzC⟩)
  · refine Or.inl (hcut.fst.eq_of_subset hA
      (hends B hcut.fst.left_mem hcut.fst.right_mem fun z hz => ?_))
    by_contra hzB
    exact hmeet ⟨z, hz, hzB⟩

end DifferentialGeometry.Topology.PlanarJordan
#print axioms DifferentialGeometry.Topology.PlanarJordan.eq_or_eq_of_isArcBetween_subset_isCutPair
