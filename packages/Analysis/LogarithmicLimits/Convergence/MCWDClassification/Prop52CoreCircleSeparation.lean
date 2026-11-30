module
public import MCWDClassification.Prop52PartialAnnulusGeometry
public import MCWDClassification.Prop52AnnularBoundarySeparation
public import MCWDClassification.Prop52NormalizedRadialEmbeddingTopology

@[expose] public section
open Set Function Metric
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- All core circles in one actual plane annulus enclose the same omitted
point. The conclusion is derived from the compact annulus between them. -/
theorem prop52_partial_coordinate_circle_bounded_side_iff
    (e : OpenPartialHomeomorph ℂ ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hS : {z : ℂ | min a b ≤ ‖z‖ ∧ ‖z‖ ≤ max a b} ⊆ e.source)
    (p : ℂ) (hp : ∀ z ∈ e.source, e z ≠ p) :
    p ∈ prop52BoundedSide (e '' sphere (0 : ℂ) a) ↔
      p ∈ prop52BoundedSide (e '' sphere (0 : ℂ) b) := by
  have ordered (r s : ℝ) (hr : 0 < r) (hrs : r < s)
      (hT : {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ s} ⊆ e.source) :
      p ∈ prop52BoundedSide (e '' sphere (0 : ℂ) r) ↔
      p ∈ prop52BoundedSide (e '' sphere (0 : ℂ) s) := by
    obtain ⟨hO, hconn, hk, hcl, hfront, hJr, hJs, hdis⟩ :=
      prop52_partial_coordinate_annulus_geometry e hr hrs hT
    apply prop52_two_complex_jordan_boundaries_bounded_side_iff
      hO hconn hk hJr hJs hdis hfront p
    rw [hcl]
    rintro ⟨z, hz, hzp⟩
    exact hp z (hT hz) hzp
  rcases lt_trichotomy a b with hab | hab | hba
  · exact ordered a b ha hab (by simpa only [min_eq_left hab.le, max_eq_right hab.le] using hS)
  · subst b; exact Iff.rfl
  · exact (ordered b a hb hba (by simpa only [min_eq_right hba.le, max_eq_left hba.le] using hS)).symm

/-- Classical rescalings of an actual univalent nonvanishing annular
embedding inherit the proved central-circle separation at EVERY core circle. -/
theorem prop52_univalent_annulus_core_separation
    (f : ℂ → ℂ) (l r : ℝ)
    (hf : DifferentiableOn ℂ f {z : ℂ | l < ‖z‖ ∧ ‖z‖ < r})
    (hi : InjOn f {z : ℂ | l < ‖z‖ ∧ ‖z‖ < r})
    (hzero : ∀ z, l < ‖z‖ ∧ ‖z‖ < r → f z ≠ 0)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hla : l < a) (har : a < r) (hlb : l < b) (hbr : b < r) :
    0 ∈ TauCeti.filledHull (f '' sphere (0 : ℂ) a) ↔
      0 ∈ TauCeti.filledHull (f '' sphere (0 : ℂ) b) := by
  let S : Set ℂ := {z | l < ‖z‖ ∧ ‖z‖ < r}
  have hO : IsOpen S := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  let e := hf.toOpenPartialHomeomorph hO hi
  have heS : e.source = S := DifferentiableOn.toOpenPartialHomeomorph_source _ _ _
  have hef : (e : ℂ → ℂ) = f := DifferentiableOn.toOpenPartialHomeomorph_coe _ _ _
  have hSa (c : ℝ) (hlc : l < c) (hcr : c < r) : sphere (0 : ℂ) c ⊆ S := by
    intro z hz
    have hn := mem_sphere_zero_iff_norm.mp hz
    exact ⟨hn ▸ hlc, hn ▸ hcr⟩
  have hza : (0 : ℂ) ∉ f '' sphere (0 : ℂ) a := by
    rintro ⟨z, hz, heq⟩; exact hzero z (hSa a hla har hz) heq
  have hzb : (0 : ℂ) ∉ f '' sphere (0 : ℂ) b := by
    rintro ⟨z, hz, heq⟩; exact hzero z (hSa b hlb hbr hz) heq
  have hband : {z : ℂ | min a b ≤ ‖z‖ ∧ ‖z‖ ≤ max a b} ⊆ e.source := by
    intro z hz
    rw [heS]
    exact ⟨(lt_min hla hlb).trans_le hz.1, hz.2.trans_lt (max_lt har hbr)⟩
  have hs := prop52_partial_coordinate_circle_bounded_side_iff e ha hb hband 0
    (by intro z hz; rw [hef]; exact hzero z (by simpa only [heS, S, mem_ofPred_eq] using hz))
  simpa only [hef, prop52BoundedSide, Set.mem_sdiff, hza, hzb,
    not_false_eq_true, and_true] using hs
end MCWDClassification


