module
public import MCWDClassification.SelectedBoundaryPeripheralSplit
@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification
/-- Select the actual peripheral frontier from the SAME graph while
KEEPING an already selected relative family HR. Coverage and disjointness
are derived from whole-edge incidence, actual carrier classification and
nonempty original open edges; no peripheral-selection premise occurs. -/
theorem finite_peripheral_selection_with_given_relative
    {S X Ω : Set ℂ} (V : Finset S) (G HR : Finset (Set S))
    (hΩ : IsOpen Ω) (hXS : X ⊆ S) (hcover : (⋃ B ∈ G,B) = univ)
    (hne : ∀ B ∈ G,((Subtype.val : S → ℂ) '' (B \ (V : Set S))).Nonempty)
    (hinc : ∀ B ∈ G,((Subtype.val : S → ℂ) '' (B \ (V : Set S))) ⊆ X ∨
      Disjoint ((Subtype.val : S → ℂ) '' (B \ (V : Set S))) X)
    (hclass : ∀ B ∈ G,((Subtype.val : S → ℂ) '' (B \ (V : Set S))) ⊆ Ω ∨
      ((Subtype.val : S → ℂ) '' (B \ (V : Set S))) ⊆ frontier Ω)
    (hHR : ∀ B ∈ HR,((Subtype.val : S → ℂ) '' (B \ (V : Set S))) ⊆ Ω) :
    ∃ HP : Finset (Set S),HP ⊆ G ∧ Disjoint HR HP ∧
      (∀ B ∈ HP,((Subtype.val : S → ℂ) '' (B \ (V : Set S))) ⊆ X) ∧
      (∀ B ∈ HP,((Subtype.val : S → ℂ) '' (B \ (V : Set S))) ⊆ frontier Ω) ∧
      ((X \ Ω) \ ((Subtype.val : S → ℂ) '' (V : Set S))) ⊆
        ⋃ B ∈ HP,(Subtype.val : S → ℂ) '' (B \ (V : Set S)) := by
  classical
  let D := fun B : Set S => (Subtype.val : S → ℂ) '' (B \ (V : Set S))
  let HP := G.filter (fun B => D B ⊆ X ∧ D B ⊆ frontier Ω)
  have hHP (B : Set S) (hB : B ∈ HP) : B ∈ G ∧ D B ⊆ X ∧ D B ⊆ frontier Ω :=
    Finset.mem_filter.mp hB
  refine ⟨HP,Finset.filter_subset _ _,?_,(fun B hB => (hHP B hB).2.1),
    (fun B hB => (hHP B hB).2.2),?_⟩
  · apply Finset.disjoint_left.mpr
    intro B hBR hBP
    obtain ⟨y,hy⟩ := hne B (hHP B hBP).1
    have hyΩ := hHR B hBR hy
    have hyfront := (hHP B hBP).2.2 hy
    exact ((hΩ.frontier_eq ▸ hyfront).2) hyΩ
  · rintro y ⟨⟨hyX,hyΩ⟩,hyV⟩
    let p : S := ⟨y,hXS hyX⟩
    have hpV : p ∉ (V : Set S) := fun h => hyV ⟨p,h,rfl⟩
    have hpG : p ∈ ⋃ B ∈ G,B := hcover.symm ▸ mem_univ p
    obtain ⟨B,hBG,hpB⟩ := mem_iUnion₂.mp hpG
    have hyB : y ∈ D B := ⟨p,⟨hpB,hpV⟩,rfl⟩
    have hBX : D B ⊆ X := by
      rcases hinc B hBG with h | h
      · exact h
      · exact False.elim (disjoint_left.mp h hyB hyX)
    have hBΩ : D B ⊆ frontier Ω := by
      rcases hclass B hBG with h | h
      · exact False.elim (hyΩ (h hyB))
      · exact h
    exact mem_iUnion₂.mpr ⟨B,Finset.mem_filter.mpr ⟨hBG,hBX,hBΩ⟩,hyB⟩
end MCWDClassification
