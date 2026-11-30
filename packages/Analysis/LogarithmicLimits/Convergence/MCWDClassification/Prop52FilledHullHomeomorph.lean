module
public import MCWDClassification.Prop52NormalizedRadialRadii

@[expose] public section
open Set Function Filter Metric Bornology
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Between proper metric spaces, a homeomorphism maps every bounded set to
a bounded set by compactness of its closure. -/
theorem prop52_homeomorph_image_isBounded
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] [ProperSpace X]
    (e : X ≃ₜ Y) (S : Set X) (hS : IsBounded S) : IsBounded (e '' S) :=
  (hS.isCompact_closure.image e.continuous).isBounded.subset (image_mono subset_closure)

theorem prop52_homeomorph_image_isBounded_iff
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] [ProperSpace X] [ProperSpace Y]
    (e : X ≃ₜ Y) (S : Set X) : IsBounded (e '' S) ↔ IsBounded S := by
  constructor
  · intro hS
    have h := prop52_homeomorph_image_isBounded e.symm (e '' S) hS
    simpa only [image_image, e.symm_apply_apply, image_id'] using h
  · exact prop52_homeomorph_image_isBounded e S

/-- The bounded complementary side transports through the actual complex /
Euclidean-plane homeomorphism. This permits reuse of the checked Jordan
boundary-cell topology without silently changing the paper's plane sets. -/
theorem prop52_homeomorph_bounded_side_iff
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] [ProperSpace X] [ProperSpace Y]
    (e : X ≃ₜ Y) (K : Set X) (x : X) :
    x ∈ TauCeti.filledHull K \ K ↔ e x ∈ TauCeti.filledHull (e '' K) \ (e '' K) := by
  have hK : e x ∈ e '' K ↔ x ∈ K := by
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact e.injective hyx ▸ hy
    · exact mem_image_of_mem e
  by_cases hx : x ∈ K
  · simp only [Set.mem_sdiff, hK, hx, not_true_eq_false, and_false]
  · have hcomp := e.image_connectedComponentIn (show x ∈ Kᶜ from hx)
    rw [e.image_compl] at hcomp
    simp only [Set.mem_sdiff, hK, hx, not_false_eq_true, and_true, TauCeti.mem_filledHull_iff]
    rw [← hcomp]
    exact (prop52_homeomorph_image_isBounded_iff e _).symm
end MCWDClassification

