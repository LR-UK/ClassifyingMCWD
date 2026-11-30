module
public import MCWDClassification.Prop52UniformUnitCircleCollar
public import Mathlib.Topology.Homeomorph.Lemmas

/-! Scalar normalization preserves the actual filled-hull separation used
in the uniform annular collar estimate. -/
@[expose] public section
open Set Filter Metric Function Complex Topology Bornology
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- A homeomorphism of the complex plane carries a filled-hull point to a
filled-hull point. Properness of the plane proves boundedness transport. -/
theorem homeomorph_map_mem_filledHull (e : ℂ ≃ₜ ℂ) {K : Set ℂ} {x : ℂ}
    (hx : x ∈ TauCeti.filledHull K) : e x ∈ TauCeti.filledHull (e '' K) := by
  by_cases hxK : x ∈ K
  · exact TauCeti.subset_filledHull (mem_image_of_mem e hxK)
  · have hxc : x ∈ Kᶜ := hxK
    have hb : IsBounded (connectedComponentIn Kᶜ x) := hx
    have hbi : IsBounded (e '' connectedComponentIn Kᶜ x) :=
      ((hb.isCompact_closure.image e.continuous).isBounded).subset
        (image_mono subset_closure)
    have he := e.image_connectedComponentIn hxc
    rw [e.image_compl] at he
    change IsBounded (connectedComponentIn (e '' K)ᶜ (e x))
    rw [← he]
    exact hbi

/-- Actual filled-hull separation is invariant under a plane
homeomorphism, without a winding or roundness hypothesis. -/
theorem mem_filledHull_image_homeomorph_iff (e : ℂ ≃ₜ ℂ) (K : Set ℂ) (x : ℂ) :
    e x ∈ TauCeti.filledHull (e '' K) ↔ x ∈ TauCeti.filledHull K := by
  constructor
  · intro h
    have hh := homeomorph_map_mem_filledHull e.symm h
    rw [e.image_symm, e.preimage_image, e.symm_apply_apply] at hh
    exact hh
  · exact homeomorph_map_mem_filledHull e

/-- Multiplication by any nonzero scalar preserves whether zero belongs
to the filled hull of the marked curve. -/
theorem zero_mem_filledHull_image_mul_iff (K : Set ℂ) (c : ℂ) (hc : c ≠ 0) :
    (0 : ℂ) ∈ TauCeti.filledHull ((fun z => c * z) '' K) ↔
      (0 : ℂ) ∈ TauCeti.filledHull K := by
  simpa only [Homeomorph.coe_mulLeft₀, mul_zero] using
    mem_filledHull_image_homeomorph_iff (Homeomorph.mulLeft₀ c hc) K 0

end MCWDClassification


