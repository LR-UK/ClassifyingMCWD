module
public import MCWDClassification.JordanSeparationBridge
public import EremenkosConjecture.ComplexJordanNeighbourhood

@[expose] public section
open Set Function Topology Schoenflies
noncomputable section
namespace MCWDClassification

/-- Any proper subset of a Jordan curve has connected plane complement.
The two Jordan regions are joined through a point omitted by that subset;
Mathlib's connected-set/closure criterion adds the remaining curve points. -/
theorem isConnected_compl_proper_jordan_subset_plane
    {C K : Set Plane} (hC : TauCeti.IsJordanCurve C) (hKC : K ⊆ C) (hne : K ≠ C) :
    IsConnected Kᶜ := by
  have hnot : ¬ C ⊆ K := fun h => hne (Subset.antisymm hKC h)
  obtain ⟨p, hpC, hpK⟩ := not_subset.mp hnot
  have hj := jordan_curve_isSeparating hC
  have hpI : p ∈ closure (inside C) :=
    frontier_subset_closure (hj.frontier_inside.symm ▸ hpC)
  have hpO : p ∈ closure (outside C) :=
    frontier_subset_closure (hj.frontier_outside.symm ▸ hpC)
  let S : Set Plane := inside C ∪ {p}
  let T : Set Plane := outside C ∪ {p}
  have hS : IsConnected S := hj.isConnected_inside.subset_closure subset_union_left
    (union_subset subset_closure (singleton_subset_iff.mpr hpI))
  have hT : IsConnected T := hj.isConnected_outside.subset_closure subset_union_left
    (union_subset subset_closure (singleton_subset_iff.mpr hpO))
  have hST : IsConnected (S ∪ T) := hS.union ⟨p, Or.inr rfl, Or.inr rfl⟩ hT
  have hsub : S ∪ T ⊆ Kᶜ := by
    rintro x ((hx | hx) | (hx | hx))
    · exact fun h => hx.1 (hKC h)
    · exact mem_singleton_iff.mp hx ▸ hpK
    · exact fun h => hx.1 (hKC h)
    · exact mem_singleton_iff.mp hx ▸ hpK
  have hI : inside C ⊆ S ∪ T := fun x hx => Or.inl (Or.inl hx)
  have hcl : Kᶜ ⊆ closure (S ∪ T) := by
    intro x hx
    by_cases hxC : x ∈ C
    · exact closure_mono hI (frontier_subset_closure (hj.frontier_inside.symm ▸ hxC))
    · have hxIO : x ∈ inside C ∪ outside C := inside_union_outside C ▸ hxC
      rcases hxIO with hxI | hxO
      · exact subset_closure (Or.inl (Or.inl hxI))
      · exact subset_closure (Or.inr (Or.inl hxO))
  exact hST.subset_closure hsub hcl

/-- The same non-separation statement in the actual complex plane,
transported through the already checked complex/Euclidean-plane chart. -/
theorem isConnected_compl_proper_jordan_subset
    {C K : Set ℂ} (hC : TauCeti.IsJordanCurve C) (hKC : K ⊆ C) (hne : K ≠ C) :
    IsConnected Kᶜ := by
  let e := EremenkosConjecture.complexPlaneHomeomorph
  have hproper : e '' K ≠ e '' C := fun he => hne (e.injective.image_injective he)
  have hJ := hC.image e.continuous.continuousOn e.injective.injOn
  have hcomp := isConnected_compl_proper_jordan_subset_plane hJ (image_mono hKC) hproper
  have him := hcomp.image e.symm e.symm.continuous.continuousOn
  have heq : e.symm '' (e '' K) = K := by
    simp only [image_image, e.symm_apply_apply, image_id']
  rwa [e.symm.image_compl, heq] at him

end MCWDClassification
