module
public import MCWDClassification.Prop52PartialAnnulusGeometry
public import MCWDClassification.Prop52OrderedJordanAnnulus
public import MCWDClassification.Prop52JordanRadialEnclosures

/-! Assemble the proved Jordan/radial placement for an actual trimmed
univalent plane annulus with the two universal collar bounds. -/
@[expose] public section
open Set Function Metric
noncomputable section
namespace MCWDClassification

/-- Two fourfold collar controls yield an actual larger concentric
enclosure and, once the radii are ordered, an actual concentric subannulus. -/
theorem prop52_two_collar_radial_enclosure
    (f : ℂ → ℂ) (S : Set ℂ) (hS : IsOpen S)
    (hf : DifferentiableOn ℂ f S) (hi : InjOn f S)
    (hne : ∀ z ∈ S, f z ≠ 0) (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hband : {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} ⊆ S)
    (h0a : (0 : ℂ) ∈ TauCeti.filledHull (f '' sphere (0 : ℂ) a))
    (h0b : (0 : ℂ) ∈ TauCeti.filledHull (f '' sphere (0 : ℂ) b))
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hca : ∀ z ∈ sphere (0 : ℂ) a, A/2 < ‖f z‖ ∧ ‖f z‖ < 2*A)
    (hcb : ∀ z ∈ sphere (0 : ℂ) b, B/2 < ‖f z‖ ∧ ‖f z‖ < 2*B) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧
      f '' {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} ⊆ {z | r/4 < ‖z‖ ∧ ‖z‖ < 4*s} ∧
      (r < s → {z : ℂ | r < ‖z‖ ∧ ‖z‖ < s} ⊆ f '' {z | a < ‖z‖ ∧ ‖z‖ < b}) := by
  let e := hf.toOpenPartialHomeomorph hS hi
  have heS : e.source = S := DifferentiableOn.toOpenPartialHomeomorph_source _ _ _
  have hef : (e : ℂ → ℂ) = f := DifferentiableOn.toOpenPartialHomeomorph_coe _ _ _
  have hgeom := prop52_partial_coordinate_annulus_geometry e ha hab (heS.symm ▸ hband)
  rw [hef] at hgeom
  obtain ⟨hUo,hUc,hUk,hcl,hfr,hJa,hJb,hdis⟩ := hgeom
  have hzero : (0 : ℂ) ∉ closure (f '' {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}) := by
    rw [hcl]
    rintro ⟨z,hz,hz0⟩
    exact hne z (hband hz) hz0
  obtain ⟨hsidea,hsideb,hcell⟩ := prop52_two_complex_jordan_boundaries_ordered_cell
    hUo hUc hUk hJa hJb hdis hfr hzero h0a h0b
  have hIA : ∀ z ∈ f '' sphere (0 : ℂ) a, A/2 < ‖z‖ ∧ ‖z‖ < 2*A := by
    rintro z ⟨w,hw,rfl⟩
    exact hca w hw
  have hIB : ∀ z ∈ f '' sphere (0 : ℂ) b, B/2 < ‖z‖ ∧ ‖z‖ < 2*B := by
    rintro z ⟨w,hw,rfl⟩
    exact hcb w hw
  rcases hcell with hcell | hcell
  · have hbounds := prop52_jordan_annular_radial_enclosures hJb hJa hcell hsideb hsidea
      (2*B) (A/2) (by positivity) (by positivity)
      (by intro z hz; have hh := hIB z hz; constructor <;> linarith)
      (by intro z hz; have hh := hIA z hz; constructor <;> linarith)
    exact ⟨2*B,A/2,by positivity,by positivity,hbounds.1,hbounds.2⟩
  · have hbounds := prop52_jordan_annular_radial_enclosures hJa hJb hcell hsidea hsideb
      (2*A) (B/2) (by positivity) (by positivity)
      (by intro z hz; have hh := hIA z hz; constructor <;> linarith)
      (by intro z hz; have hh := hIB z hz; constructor <;> linarith)
    exact ⟨2*A,B/2,by positivity,by positivity,hbounds.1,hbounds.2⟩

end MCWDClassification
