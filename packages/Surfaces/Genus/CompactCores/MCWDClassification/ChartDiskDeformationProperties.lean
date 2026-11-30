module
/- Adapted from the proof of isChartDisk.isHomotopyEquivInclusion_annulus
in qinz1yang/differential-geometry at
bafefb7ce5ce7e40417641d67e6e95727b7bba1f, original
DifferentialGeometry/Topology/Homology/Punctures/ChartDiskRetract.lean.
Apache-2.0; original contributor attribution is retained in the imported source.
This version retains the proved deformation properties for lifting. -/
public import MCWDClassification.CoveringPreimageDeformation

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric
open scoped Topology ContinuousMap
noncomputable section
namespace MCWDClassification
open DifferentialGeometry.Topology

/-- Retain the continuity, endpoint, preservation and stationarity
properties of the existing chart-disk annulus homotopy. These are the
actual properties required to lift that same deformation through a
covering, rather than merely using an abstract homotopy equivalence. -/
theorem chartDisk_annulusHomotopy_properties
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {e : Disk n → M} (he : isChartDisk e) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {B : Set M} (hB₁ : e '' {v | ρ < ‖(v : EuclideanSpace ℝ (Fin n))‖} ⊆ B)
    (hB₂ : Disjoint B (e '' {v | ‖(v : EuclideanSpace ℝ (Fin n))‖ ≤ ρ})) :
    ContinuousOn he.annulusHomotopy (univ ×ˢ B) ∧
      (∀ x ∈ B, he.annulusHomotopy (0, x) = x) ∧
      (∀ x ∈ B, he.annulusHomotopy (1, x) ∈
        B \ e '' {v | ρ < ‖(v : EuclideanSpace ℝ (Fin n))‖ ∧
          ‖(v : EuclideanSpace ℝ (Fin n))‖ < 1}) ∧
      (∀ t, ∀ x ∈ B, he.annulusHomotopy (t, x) ∈ B) ∧
      (∀ t, ∀ x ∈ B \ e '' {v | ρ < ‖(v : EuclideanSpace ℝ (Fin n))‖ ∧
          ‖(v : EuclideanSpace ℝ (Fin n))‖ < 1}, he.annulusHomotopy (t, x) = x) := by
  have hBv : ∀ v : Disk n, e v ∈ B → ρ < ‖(v : EuclideanSpace ℝ (Fin n))‖ := fun v hv =>
    not_le.1 fun h => Set.disjoint_left.1 hB₂ hv ⟨v, h, rfl⟩
  have hne : ∀ v : Disk n, e v ∈ B → (v : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
    intro v hv h
    have := hBv v hv
    rw [h, norm_zero] at this
    exact absurd hρ (not_le.2 this)
  have hpres : ∀ t, ∀ x ∈ B, he.annulusHomotopy (t, x) ∈ B := by
    intro t x hx
    by_cases hx' : x ∈ range e
    · obtain ⟨v, rfl⟩ := hx'
      rw [he.annulusHomotopy_apply]
      exact hB₁ ⟨_, lt_of_lt_of_le (hBv v hx) (norm_le_norm_annulusDeform t (hne v hx)), rfl⟩
    · rw [he.annulusHomotopy_of_notMem t hx']
      exact hx
  refine ⟨?_, (fun x _ => he.annulusHomotopy_zero x), ?_, hpres, ?_⟩
  · refine continuousOn_of_isClosed_cover
      (s := univ ×ˢ (e '' {v | ρ ≤ ‖(v : EuclideanSpace ℝ (Fin n))‖}))
      (t := univ ×ˢ (e '' diskInterior n)ᶜ) ?_ ?_ ?_ ?_ ?_
    · exact isClosed_univ.prod (he.isClosedEmbedding.isClosedMap _
        (isClosed_le continuous_const (continuous_norm.comp continuous_subtype_val)))
    · exact isClosed_univ.prod he.isOpen_image_diskInterior.isClosed_compl
    · rintro ⟨t, x⟩ ⟨-, hx⟩
      by_cases h : x ∈ e '' diskInterior n
      · obtain ⟨v, -, rfl⟩ := h
        exact Or.inl ⟨mem_univ _, v, (hBv v hx).le, rfl⟩
      · exact Or.inr ⟨mem_univ _, h⟩
    · refine (he.continuousOn_annulusHomotopy (S := {v | e v ∈ B}) hne).mono ?_
      rintro ⟨t, x⟩ ⟨⟨-, hxB⟩, -, v, -, rfl⟩
      exact ⟨mem_univ _, v, hxB, rfl⟩
    · refine continuous_snd.continuousOn.congr ?_
      rintro ⟨t, x⟩ ⟨-, -, hx⟩
      exact he.annulusHomotopy_of_notMem_image_diskInterior t hx
  · intro x hx
    refine ⟨hpres 1 x hx, ?_⟩
    by_cases hx' : x ∈ range e
    · obtain ⟨v, rfl⟩ := hx'
      rw [he.annulusHomotopy_apply, he.injective.mem_set_image]
      intro h
      exact h.2.ne (norm_annulusDeform_one (hne v hx))
    · rw [he.annulusHomotopy_of_notMem 1 hx']
      exact fun h => hx' (image_subset_range _ _ h)
  · rintro t x ⟨hxB, hx⟩
    by_cases hx' : x ∈ e '' diskInterior n
    · obtain ⟨v, hv, rfl⟩ := hx'
      exact absurd ⟨v, ⟨hBv v hxB, mem_diskInterior.1 hv⟩, rfl⟩ hx
    · exact he.annulusHomotopy_of_notMem_image_diskInterior t hx'

#print axioms chartDisk_annulusHomotopy_properties
end MCWDClassification
