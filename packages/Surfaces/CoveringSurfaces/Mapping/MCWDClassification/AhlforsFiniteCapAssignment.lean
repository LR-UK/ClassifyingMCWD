module
public import MCWDClassification.AhlforsFiniteRelativeCaps

@[expose] public section
noncomputable section
open Set
namespace MCWDClassification

/-- Ahlfors' finite-family topological assignment: one separated open part
is contained in the union of the actual small caps. The conclusion is derived
from actual relative-arc disjointness and connected-exterior topology; it is
not a measure estimate with that containment supplied as an assumption. -/
theorem finite_relative_caps_region_assignment
    (s : Finset (Set ℂ)) {U A B : Set ℂ} (hU : IsOpen U) (hcU : IsConnected U)
    (hC : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hUC : ∀ C ∈ s,IsConnected (U ∩ C))
    (hcap : ∀ C ∈ s,ComplexApproximation.fill C \ C ⊆ U)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint (U ∩ C) (U ∩ D))
    (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B)
    (hAU : A ⊆ U) (hBU : B ⊆ U)
    (hcover : U \ ⋃ C ∈ s,C ⊆ A ∪ B) :
    A ⊆ ⋃ C ∈ s,ComplexApproximation.fill C ∨
    B ⊆ ⋃ C ∈ s,ComplexApproximation.fill C := by
  have hE := isPreconnected_sdiff_finite_relative_jordan_caps s hU hcU hC hUC hcap hdis
  have hEcover : U \ ⋃ C ∈ s,ComplexApproximation.fill C ⊆ A ∪ B := by
    intro x hx
    apply hcover
    refine ⟨hx.1,?_⟩
    intro hn
    obtain ⟨C,hxC⟩ := mem_iUnion.mp hn
    obtain ⟨hCs,hxC⟩ := mem_iUnion.mp hxC
    exact hx.2 (mem_iUnion.mpr ⟨C,mem_iUnion.mpr
      ⟨hCs,ComplexApproximation.subset_fill C hxC⟩⟩)
  rcases IsPreconnected.subset_or_subset hA hB hAB hEcover hE with heA | heB
  · apply Or.inr
    intro x hx
    by_contra hn
    exact disjoint_left.mp hAB (heA ⟨hBU hx,hn⟩) hx
  · apply Or.inl
    intro x hx
    by_contra hn
    exact disjoint_left.mp hAB hx (heB ⟨hAU hx,hn⟩)

end MCWDClassification
