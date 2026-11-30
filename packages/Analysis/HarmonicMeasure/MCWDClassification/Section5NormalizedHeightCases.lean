module
public import MCWDClassification.Section5RetainedHeightCases

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric Complex AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Preferred limits tending to identity preserve the full positive height
union range in half-plane coordinates. -/
theorem iUnion_range_preferred_halfPlane_height
    (G : ℕ → unitDisc → unitDisc) (hG : ∀ n, Continuous (G n))
    (ht : TendstoLocallyUniformly G id atTop) (p : Circle) :
    (⋃ n, range (fun x => (boundaryCayley p (G n x)).im)) = Ioi (0 : ℝ) := by
  have hc : Continuous (fun x : unitDisc => (boundaryCayley p x).im) :=
    continuous_im.comp ((analyticOnNhd_boundaryCayley p).continuousOn.comp_continuous
      continuous_subtype_val (fun x => x.property))
  exact (iUnion_range_height_of_tail_identity G hG ht _ hc
    ((boundaryCayley_height_range p).symm ▸ isOpen_Ioi)).trans (boundaryCayley_height_range p)

/-- Preferred limits tending to identity preserve the full strip height
union range. -/
theorem iUnion_range_preferred_strip_height
    (G : ℕ → unitDisc → unitDisc) (hG : ∀ n, Continuous (G n))
    (ht : TendstoLocallyUniformly G id atTop) (p : Circle) (x : ℝ) :
    (⋃ n, range (fun a => (boundaryStrip p x (G n a)).im)) = Ioo (0 : ℝ) Real.pi := by
  have hc : Continuous (fun a : unitDisc => (boundaryStrip p x a).im) :=
    continuous_im.comp ((analyticOnNhd_boundaryStrip p x).continuousOn.comp_continuous
      continuous_subtype_val (fun a => a.property))
  exact (iUnion_range_height_of_tail_identity G hG ht _ hc
    ((boundaryStrip_height_range p x).symm ▸ isOpen_Ioo)).trans (boundaryStrip_height_range p x)

namespace PreferredDiscLift.AnnularCoordinateData
variable {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
variable {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
variable {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
variable (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
variable (hgeom : EventuallyGeometricallyConverges
  (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (H : Set DiscAut))
variable (hfull : ∀ t : ℝ, ∃ γ : H, ∀ a, c (γ.val.val a) = c a + (t : ℂ))
variable (u v : ∀ n, F.U n → ℝ)
variable (hdesc : ∀ n a, v n ((P.cover n).projection a) = (c (G n a)).im)
variable (α β : ℝ) (hα : α ≠ 0) (hαβ : ∀ n x, v n x = α * u n x + β)
include A hc hgeom hfull v hdesc α β hα hαβ

/-- Interval normalization determines both endpoint values of the SAME
chosen harmonic family. The two possible orientations are retained. -/
theorem normalized_interval_family_height_case
    (hrange : (⋃ n, range (u n)) = Ioo (0 : ℝ) 1) :
    ∃ p q : Circle, p ≠ q ∧ ∃ a b : ℝ,
      ((b = 0 ∧ a * Real.pi = 1) ∨ (b = 1 ∧ a * Real.pi = -1)) ∧
      ∀ n x, u n ((P.cover n).projection x) =
        a * (boundaryStrip p (boundaryCayley p (q : ℂ)).re (G n x)).im + b := by
  rcases MCWDClassification.PreferredDiscLift.AnnularCoordinateData.affine_family_height_cases A hc hgeom hfull u v hdesc α β hα hαβ with
    ⟨p, a, b, _, hf⟩ | ⟨p, q, hpq, a, b, _, hf⟩
  · have hu := iUnion_range_affine_cover_height F.U unitDisc
      (fun n => (P.cover n).projection) (fun n => (P.cover n).surjective)
      u (fun n x => (boundaryCayley p (G n x)).im) a b hf
    rw [hrange, iUnion_range_preferred_halfPlane_height G
      (fun n => (A.holomorphic n).continuous) A.limit_identity p] at hu
    exact False.elim (affine_halfline_image_ne_interval a b hu.symm)
  · have hu := iUnion_range_affine_cover_height F.U unitDisc
      (fun n => (P.cover n).projection) (fun n => (P.cover n).surjective)
      u (fun n x => (boundaryStrip p (boundaryCayley p (q : ℂ)).re (G n x)).im) a b hf
    rw [hrange, iUnion_range_preferred_strip_height G
      (fun n => (A.holomorphic n).continuous) A.limit_identity p (boundaryCayley p (q : ℂ)).re] at hu
    exact ⟨p, q, hpq, a, b, affine_interval_image_normalization Real.pi a b Real.pi_pos hu.symm, hf⟩

/-- Half-line normalization forces the half-plane coordinate with positive
scale and zero intercept, for the SAME chosen family. -/
theorem normalized_halfline_family_height_case
    (hrange : (⋃ n, range (u n)) = Ioi (0 : ℝ)) :
    ∃ (p : Circle) (a : ℝ), 0 < a ∧ ∀ n x,
      u n ((P.cover n).projection x) = a * (boundaryCayley p (G n x)).im := by
  rcases MCWDClassification.PreferredDiscLift.AnnularCoordinateData.affine_family_height_cases A hc hgeom hfull u v hdesc α β hα hαβ with
    ⟨p, a, b, _, hf⟩ | ⟨p, q, _, a, b, _, hf⟩
  · have hu := iUnion_range_affine_cover_height F.U unitDisc
      (fun n => (P.cover n).projection) (fun n => (P.cover n).surjective)
      u (fun n x => (boundaryCayley p (G n x)).im) a b hf
    rw [hrange, iUnion_range_preferred_halfPlane_height G
      (fun n => (A.holomorphic n).continuous) A.limit_identity p] at hu
    obtain ⟨ha, hb⟩ := affine_halfline_image_normalization a b hu.symm
    exact ⟨p, a, ha, fun n x => by simpa [hb] using hf n x⟩
  · have hu := iUnion_range_affine_cover_height F.U unitDisc
      (fun n => (P.cover n).projection) (fun n => (P.cover n).surjective)
      u (fun n x => (boundaryStrip p (boundaryCayley p (q : ℂ)).re (G n x)).im) a b hf
    rw [hrange, iUnion_range_preferred_strip_height G
      (fun n => (A.holomorphic n).continuous) A.limit_identity p (boundaryCayley p (q : ℂ)).re] at hu
    exact False.elim (affine_interval_image_ne_halfline Real.pi a b Real.pi_pos hu.symm)

end PreferredDiscLift.AnnularCoordinateData
end MCWDClassification
