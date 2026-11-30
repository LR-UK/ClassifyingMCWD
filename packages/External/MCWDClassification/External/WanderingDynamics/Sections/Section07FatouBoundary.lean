module
/- Retained complete source from WanderingDynamics (local source snapshot), Apache-2.0.
Only module exposure/import paths and Lean compatibility adapted here.
See audit/references/TheoremAEntirePropagationReuse_2026-11-07.json. -/
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-!
# Boundary transport for bounded Fatou components

These lemmas provide a topological alternative to the boundary-transport
part of Riemann--Hurwitz. No simple-connectivity equivalence is assumed here.
-/

open Set Metric Bornology

namespace WanderingDynamics.Paper

set_option autoImplicit false

/-- In a preconnected space, a closed set with preconnected frontier is
preconnected. -/
theorem isPreconnected_of_isClosed_of_frontier
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {C : Set X} (hC : IsClosed C) (hfront : IsPreconnected (frontier C)) :
    IsPreconnected C := by
  by_cases hCU : C = univ
  · simpa [hCU] using (isPreconnected_univ : IsPreconnected (univ : Set X))
  have hside : ∀ A B : Set X, IsClosed A → IsClosed B →
      C ⊆ A ∪ B → Disjoint A B → frontier C ⊆ A → C ⊆ A := by
    intro A B hA hB hcover hdis hboundary
    have heq : C ∩ B = interior C \ A := by
      ext x
      constructor
      · rintro ⟨hxC, hxB⟩
        have hxA : x ∉ A := fun hxA => Set.disjoint_left.mp hdis hxA hxB
        refine ⟨?_, hxA⟩
        by_contra hn
        exact hxA (hboundary ⟨hC.closure_eq.symm ▸ hxC, hn⟩)
      · rintro ⟨hxC, hxA⟩
        exact ⟨interior_subset hxC, (hcover (interior_subset hxC)).resolve_left hxA⟩
    have hclopen : IsClopen (C ∩ B) :=
      ⟨hC.inter hB, by rw [heq]; exact isOpen_interior.sdiff hA⟩
    have hempty : C ∩ B = ∅ := (isClopen_iff.mp hclopen).resolve_right (by
      intro h
      apply hCU
      exact eq_univ_of_univ_subset (h ▸ inter_subset_left))
    intro x hx
    rcases hcover hx with ha | hb
    · exact ha
    · exact False.elim (by have := show x ∈ (∅ : Set X) from hempty ▸ ⟨hx, hb⟩; simp at this)
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed hC).mpr
  intro A B hA hB hcover hdis
  have hfcover : frontier C ⊆ A ∪ B :=
    (frontier_subset_closure.trans (by rw [hC.closure_eq])).trans hcover
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hfront A B hA hB hfcover
      (by rw [hdis.inter_eq, inter_empty]) with hfa | hfb
  · exact Or.inl (hside A B hA hB hcover hdis hfa)
  · exact Or.inr (hside B A hB hA (by simpa [union_comm] using hcover) hdis.symm hfb)

/-- An open plane set with connected frontier and nonempty complement
has connected complement. Boundedness is unnecessary. -/
theorem isConnected_compl_of_isOpen_of_connected_frontier
    {U : Set ℂ} (hU : IsOpen U) (hne : Uᶜ.Nonempty)
    (hfront : IsConnected (frontier U)) : IsConnected Uᶜ := by
  refine ⟨hne, isPreconnected_of_isClosed_of_frontier hU.isClosed_compl ?_⟩
  simpa only [frontier_compl] using hfront.isPreconnected


/-- A continuous map on the plane transports the entire boundary of a
bounded open set onto the boundary of its open image, provided no boundary
point maps into that image. -/
theorem image_frontier_of_bounded_open_boundary_avoids
    (F : ℂ → ℂ) (hF : Continuous F) {U V : Set ℂ}
    (_hUopen : IsOpen U) (hUbounded : IsBounded U) (hVopen : IsOpen V)
    (himage : F '' U = V)
    (hboundary : ∀ z ∈ frontier U, F z ∉ V) :
    F '' frontier U = frontier V := by
  have hclosure : IsCompact (closure U) :=
    isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hUbounded.closure⟩
  have hclosed : IsClosed (F '' closure U) := (hclosure.image hF).isClosed
  have hclImage : F '' closure U = closure V := by
    apply subset_antisymm
    · simpa only [himage] using image_closure_subset_closure_image hF (s := U)
    · apply closure_minimal _ hclosed
      rw [← himage]
      exact image_mono subset_closure
  apply subset_antisymm
  · rintro y ⟨z, hz, rfl⟩
    change F z ∈ closure V ∧ F z ∉ interior V
    refine ⟨?_, by simpa only [hVopen.interior_eq] using hboundary z hz⟩
    rw [← hclImage]
    exact ⟨z, frontier_subset_closure hz, rfl⟩
  · intro y hy
    have hycl : y ∈ F '' closure U := hclImage.symm ▸ frontier_subset_closure hy
    obtain ⟨z, hz, rfl⟩ := hycl
    refine ⟨z, ⟨hz, ?_⟩, rfl⟩
    intro hzin
    have hzU : z ∈ U := interior_subset hzin
    have hyV : F z ∈ V := himage ▸ mem_image_of_mem F hzU
    exact hy.2 (hVopen.interior_eq.symm ▸ hyV)

/-- Connectedness of the source frontier gives connectedness of the
complement of the image under the boundary-avoidance hypotheses. -/
theorem connected_compl_image_of_connected_frontier
    (F : ℂ → ℂ) (hF : Continuous F) {U V : Set ℂ}
    (hUopen : IsOpen U) (hUbounded : IsBounded U) (hVopen : IsOpen V)
    (himage : F '' U = V) (hne : Vᶜ.Nonempty)
    (hboundary : ∀ z ∈ frontier U, F z ∉ V)
    (hfront : IsConnected (frontier U)) : IsConnected Vᶜ := by
  apply isConnected_compl_of_isOpen_of_connected_frontier hVopen hne
  rw [← image_frontier_of_bounded_open_boundary_avoids F hF hUopen hUbounded
    hVopen himage hboundary]
  exact hfront.image F hF.continuousOn


/-- A continuous open map sends a nonempty bounded open set onto a
preconnected target when it maps into the target and its boundary avoids it. -/
theorem image_eq_of_bounded_open_boundary_avoids
    (F : ℂ → ℂ) (hF : Continuous F) (hFopen : IsOpenMap F)
    {U V : Set ℂ} (hUopen : IsOpen U) (hUbounded : IsBounded U)
    (hUne : U.Nonempty) (hVconn : IsPreconnected V)
    (hmap : MapsTo F U V)
    (hboundary : ∀ z ∈ frontier U, F z ∉ V) : F '' U = V := by
  apply subset_antisymm hmap.image_subset
  apply hVconn.subset_of_closure_inter_subset (hFopen U hUopen)
  · obtain ⟨z, hz⟩ := hUne
    exact ⟨F z, hmap hz, mem_image_of_mem F hz⟩
  · rintro y ⟨hy, hyV⟩
    have hclosure : IsCompact (closure U) :=
      isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hUbounded.closure⟩
    have hsub : closure (F '' U) ⊆ F '' closure U :=
      closure_minimal (image_mono subset_closure) (hclosure.image hF).isClosed
    obtain ⟨z, hz, rfl⟩ := hsub hy
    have hzU : z ∈ U := by
      by_contra hnot
      have hzfr : z ∈ frontier U :=
        ⟨hz, by simpa only [hUopen.interior_eq] using hnot⟩
      exact hboundary z hzfr hyV
    exact mem_image_of_mem F hzU

end WanderingDynamics.Paper





