module
public import MCWDClassification.AhlforsAttachedCapRemoval

@[expose] public section
noncomputable section
open Set Topology
namespace MCWDClassification

/-- The actual bounded side of a complex Jordan curve is connected. -/
theorem jordan_filled_cap_isConnected {C : Set ℂ} (hC : TauCeti.IsJordanCurve C) :
    IsConnected (ComplexApproximation.fill C \ C) := by
  let e := EremenkosConjecture.complexPlaneHomeomorph
  have he : ComplexApproximation.fill C \ C = e ⁻¹' Schoenflies.inside (e '' C) := by
    ext x
    exact prop52_complex_boundedSide_plane_inside_iff C x
  rw [he]
  exact e.isConnected_preimage.mpr (jordan_curve_isSeparating
    (hC.image e.continuous.continuousOn e.injective.injOn)).isConnected_inside

/-- A preconnected set avoiding a Jordan curve lies entirely on one side.
This is the existing open-set separation criterion with actual Jordan sides. -/
theorem preconnected_avoiding_jordan_side {C S : Set ℂ}
    (hC : TauCeti.IsJordanCurve C) (hS : IsPreconnected S) (hdis : Disjoint S C) :
    S ⊆ ComplexApproximation.fill C \ C ∨ S ⊆ (ComplexApproximation.fill C)ᶜ := by
  apply IsPreconnected.subset_or_subset (prop52_jordan_boundedSide_open hC)
    (ComplexApproximation.isClosed_fill hC.isClosed).isOpen_compl _ _ hS
  · exact disjoint_left.mpr (fun _ hx hy => hy hx.1)
  · intro x hx
    by_cases hf : x ∈ ComplexApproximation.fill C
    · exact Or.inl ⟨hf,disjoint_left.mp hdis hx⟩
    · exact Or.inr hf

/-- If the relative boundary of D is in C's bounded cap, the actual relative
filled D is contained in relative filled C, provided a common exterior point
fixes the exterior side. Boundary closing chords outside U may overlap. -/
theorem relative_fill_subset_of_relative_boundary_inside {U C D : Set ℂ}
    (hU : IsOpen U) (hcU : IsConnected U)
    (hC : TauCeti.IsJordanCurve C) (hD : TauCeti.IsJordanCurve D)
    (hUC : IsConnected (U ∩ C)) (hcapC : ComplexApproximation.fill C \ C ⊆ U)
    (hDC : U ∩ D ⊆ ComplexApproximation.fill C \ C)
    {o : ℂ} (hoU : o ∈ U) (hoC : o ∉ ComplexApproximation.fill C)
    (hoD : o ∉ ComplexApproximation.fill D) :
    U ∩ ComplexApproximation.fill D ⊆ U ∩ ComplexApproximation.fill C := by
  have hE := isPreconnected_domain_sdiff_filled_jordan_cap hU hcU hC hUC hcapC
  have hdis : Disjoint (U \ ComplexApproximation.fill C) D := by
    apply disjoint_left.mpr
    intro x hx hxD
    exact hx.2 (hDC ⟨hx.1,hxD⟩).1
  have hED : U \ ComplexApproximation.fill C ⊆ (ComplexApproximation.fill D)ᶜ := by
    rcases preconnected_avoiding_jordan_side hD hE hdis with hi | he
    · exact (hoD (hi ⟨hoU,hoC⟩).1).elim
    · exact he
  intro x hx
  refine ⟨hx.1,?_⟩
  by_contra hn
  exact hED ⟨hx.1,hn⟩ hx.2

/-- Relative caps with disjoint connected relative boundary arcs are nested
or disjoint, once a common exterior point fixes the selected sides. No
nonintersection of their full Jordan closing boundaries is assumed. -/
theorem relative_jordan_fills_trichotomy {U C D : Set ℂ}
    (hU : IsOpen U) (hcU : IsConnected U)
    (hC : TauCeti.IsJordanCurve C) (hD : TauCeti.IsJordanCurve D)
    (hUC : IsConnected (U ∩ C)) (hUD : IsConnected (U ∩ D))
    (hcapC : ComplexApproximation.fill C \ C ⊆ U)
    (hcapD : ComplexApproximation.fill D \ D ⊆ U)
    (hdis : Disjoint (U ∩ C) (U ∩ D))
    {o : ℂ} (hoU : o ∈ U) (hoC : o ∉ ComplexApproximation.fill C)
    (hoD : o ∉ ComplexApproximation.fill D) :
    U ∩ ComplexApproximation.fill C ⊆ U ∩ ComplexApproximation.fill D ∨
    U ∩ ComplexApproximation.fill D ⊆ U ∩ ComplexApproximation.fill C ∨
    Disjoint (U ∩ ComplexApproximation.fill C) (U ∩ ComplexApproximation.fill D) := by
  have hDC : Disjoint (U ∩ D) C := disjoint_left.mpr
    (fun x hx hxC => disjoint_left.mp hdis ⟨hx.1,hxC⟩ hx)
  have hCD : Disjoint (U ∩ C) D := disjoint_left.mpr
    (fun x hx hxD => disjoint_left.mp hdis hx ⟨hx.1,hxD⟩)
  rcases preconnected_avoiding_jordan_side hC hUD.isPreconnected hDC with hDi | hDe
  · exact Or.inr (Or.inl (relative_fill_subset_of_relative_boundary_inside
      hU hcU hC hD hUC hcapC hDi hoU hoC hoD))
  rcases preconnected_avoiding_jordan_side hD hUC.isPreconnected hCD with hCi | hCe
  · exact Or.inl (relative_fill_subset_of_relative_boundary_inside
      hU hcU hD hC hUD hcapD hCi hoU hoD hoC)
  have hID : Disjoint (ComplexApproximation.fill C \ C) D := by
    apply disjoint_left.mpr
    intro x hx hxD
    exact hDe ⟨hcapC hx,hxD⟩ hx.1
  have hIe : ComplexApproximation.fill C \ C ⊆ (ComplexApproximation.fill D)ᶜ := by
    rcases preconnected_avoiding_jordan_side hD (jordan_filled_cap_isConnected hC).isPreconnected
      hID with hi | he
    · have hcl : ComplexApproximation.fill C ⊆ ComplexApproximation.fill D := by
        change TauCeti.filledHull C ⊆ ComplexApproximation.fill D
        rw [← prop52_closure_jordan_boundedSide hC]
        exact closure_minimal (fun x hx => (hi hx).1) (ComplexApproximation.isClosed_fill hD.isClosed)
      obtain ⟨x,hxU,hxC⟩ := hUC.nonempty
      exact (hCe ⟨hxU,hxC⟩ (hcl (ComplexApproximation.subset_fill C hxC))).elim
    · exact he
  apply Or.inr ∘ Or.inr
  apply disjoint_left.mpr
  intro x hx hy
  by_cases hxC : x ∈ C
  · exact hCe ⟨hx.1,hxC⟩ hy.2
  · exact hIe ⟨hx.2,hxC⟩ hy.2

end MCWDClassification
