module
public import MCWDClassification.NamedAlignedBranchSideMass
@[expose] public section
noncomputable section
open Set Filter Function
open scoped Topology ENNReal
namespace MCWDClassification

/-- Exact local geometry of a canonical superlevel on a genuine two-sided
physical plaque. A missing central edge retains BOTH occupied sides. -/
theorem TwoSidedCurvePlaque.superlevel_inter_neighborhood
    {X : Type*} [TopologicalSpace X] {S : Set X} {p : X}
    (P : TwoSidedCurvePlaque S p) (v : X → ℕ∞) (base left right level : ℕ∞)
    (hbase : ∀ x ∈ S ∩ P.neighborhood,v x = base)
    (hleft : ∀ x ∈ P.lower,v x = left) (hright : ∀ x ∈ P.upper,v x = right)
    (hbl : base ≤ left) (hbr : base ≤ right) :
    {x | level ≤ v x} ∩ P.neighborhood =
      if level ≤ base then P.neighborhood else
        (if level ≤ left then P.lower else ∅) ∪
        (if level ≤ right then P.upper else ∅) := by
  classical
  have hparts (x : X) (hx : x ∈ P.neighborhood) : x ∈ S ∨ x ∈ P.lower ∪ P.upper := by
    by_cases h : x ∈ S
    · exact Or.inl h
    · exact Or.inr (P.union_eq.symm ▸ ⟨hx,h⟩)
  have hsub : P.lower ∪ P.upper ⊆ P.neighborhood := by
    rw [P.union_eq]
    exact sdiff_subset
  by_cases hb : level ≤ base
  · simp only [ite_eq_left hb]
    apply Subset.antisymm inter_subset_right
    intro x hx
    refine ⟨?_,hx⟩
    rcases hparts x hx with h | h | h
    · simpa only [mem_ofPred_eq,hbase x ⟨h,hx⟩] using hb
    · simpa only [mem_ofPred_eq,hleft x h] using hb.trans hbl
    · simpa only [mem_ofPred_eq,hright x h] using hb.trans hbr
  · simp only [ite_eq_right hb]
    ext x
    constructor
    · rintro ⟨hv,hx⟩
      rcases hparts x hx with h | h | h
      · exact False.elim (hb ((hbase x ⟨h,hx⟩) ▸ hv))
      · have hl : level ≤ left := (hleft x h) ▸ hv
        exact Or.inl (by simpa only [ite_eq_left hl] using h)
      · have hr : level ≤ right := (hright x h) ▸ hv
        exact Or.inr (by simpa only [ite_eq_left hr] using h)
    · intro hx
      rcases hx with hl | hr
      · split_ifs at hl with hh
        · exact ⟨by simpa only [mem_ofPred_eq,hleft x hl] using hh,hsub (Or.inl hl)⟩
        · exact False.elim hl
      · split_ifs at hr with hh
        · exact ⟨by simpa only [mem_ofPred_eq,hright x hr] using hh,hsub (Or.inr hr)⟩
        · exact False.elim hr

/-- An actual canonical layer has exactly the physical curve as its local
frontier when its central value is missing and at least one genuine side
is occupied. Both-side occupancy remains allowed and is not collapsed. -/
theorem TwoSidedCurvePlaque.superlevel_frontier_inter_neighborhood
    {X : Type*} [TopologicalSpace X] {S : Set X} {p : X}
    (P : TwoSidedCurvePlaque S p) (v : X → ℕ∞) (base left right level : ℕ∞)
    (hbase : ∀ x ∈ S ∩ P.neighborhood,v x = base)
    (hleft : ∀ x ∈ P.lower,v x = left) (hright : ∀ x ∈ P.upper,v x = right)
    (hbl : base ≤ left) (hbr : base ≤ right) :
    frontier {x | level ≤ v x} ∩ P.neighborhood =
      if ¬ level ≤ base ∧ (level ≤ left ∨ level ≤ right) then S ∩ P.neighborhood else ∅ := by
  classical
  let T := {x | level ≤ v x}
  have hparts (x : X) (hx : x ∈ P.neighborhood) (h : x ∉ S) : x ∈ P.lower ∪ P.upper :=
    P.union_eq.symm ▸ ⟨hx,h⟩
  have hnofront {A : Set X} (hA : IsOpen A) {x : X} (hx : x ∈ A)
      (hsub : A ⊆ T ∨ A ⊆ Tᶜ) : x ∉ frontier T := by
    rw [frontier_eq_inter_compl_interior]
    intro hf
    rcases hsub with h | h
    · exact hf.1 (interior_mono h (hA.interior_eq.symm ▸ hx))
    · exact hf.2 (interior_mono h (hA.interior_eq.symm ▸ hx))
  have hside {A : Set X} (hA : IsOpen A) {value : ℕ∞}
      (hc : ∀ x ∈ A,v x = value) {x : X} (hx : x ∈ A) : x ∉ frontier T := by
    apply hnofront hA hx
    by_cases h : level ≤ value
    · left; intro y hy; simpa only [T,mem_ofPred_eq,hc y hy] using h
    · right; intro y hy hv; exact h ((hc y hy) ▸ hv)
  have hlocal := P.superlevel_inter_neighborhood v base left right level hbase hleft hright hbl hbr
  have hforward {x : X} (hx : x ∈ frontier T) (hxO : x ∈ P.neighborhood) :
      x ∈ S ∧ ¬ level ≤ base ∧ (level ≤ left ∨ level ≤ right) := by
    have hxS : x ∈ S := by
      by_contra hn
      rcases hparts x hxO hn with hl | hr
      · exact hside P.lower_open hleft hl hx
      · exact hside P.upper_open hright hr hx
    have hb : ¬ level ≤ base := by
      intro hb
      have hOT : P.neighborhood ⊆ T := by
        intro y hy
        have hh : y ∈ T ∩ P.neighborhood := by rw [hlocal,ite_eq_left hb]; exact hy
        exact hh.1
      exact hnofront P.neighborhood_open hxO (Or.inl hOT) hx
    have hsome : level ≤ left ∨ level ≤ right := by
      by_contra hn
      have hl : ¬ level ≤ left := fun h => hn (Or.inl h)
      have hr : ¬ level ≤ right := fun h => hn (Or.inr h)
      have hOT : P.neighborhood ⊆ Tᶜ := by
        intro y hy hv
        have hh : y ∈ T ∩ P.neighborhood := ⟨hv,hy⟩
        rw [hlocal,ite_eq_right hb,ite_eq_right hl,ite_eq_right hr,union_empty] at hh
        exact hh
      exact hnofront P.neighborhood_open hxO (Or.inr hOT) hx
    exact ⟨hxS,hb,hsome⟩
  have hback {x : X} (hxS : x ∈ S) (hxO : x ∈ P.neighborhood)
      (hb : ¬ level ≤ base) (hsome : level ≤ left ∨ level ≤ right) : x ∈ frontier T := by
    have hnot : x ∉ T := fun hx => hb ((hbase x ⟨hxS,hxO⟩) ▸ hx)
    have hcl : x ∈ closure T := by
      rcases hsome with hl | hr
      · apply closure_mono (show P.lower ⊆ T from fun y hy => by simpa only [T,mem_ofPred_eq,hleft y hy] using hl)
        exact (P.approaches ⟨hxS,hxO⟩).1
      · apply closure_mono (show P.upper ⊆ T from fun y hy => by simpa only [T,mem_ofPred_eq,hright y hy] using hr)
        exact (P.approaches ⟨hxS,hxO⟩).2
    rw [frontier_eq_closure_inter_closure]
    exact ⟨hcl,subset_closure hnot⟩
  by_cases h : ¬ level ≤ base ∧ (level ≤ left ∨ level ≤ right)
  · rw [ite_eq_left h]
    apply Subset.antisymm
    · rintro x ⟨hx,hxO⟩
      exact ⟨(hforward hx hxO).1,hxO⟩
    · rintro x ⟨hxS,hxO⟩
      exact ⟨hback hxS hxO h.1 h.2,hxO⟩
  · rw [ite_eq_right h]
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx,hxO⟩
    exact False.elim (h (hforward hx hxO).2)
end MCWDClassification
