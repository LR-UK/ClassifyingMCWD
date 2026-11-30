module
public import MCWDClassification.Prop52CenteredRoundEnvelope
public import MCWDClassification.ClosedSubbandIdentification

@[expose] public section
open Set Function Filter Metric
open scoped Topology
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification

/-- The rotation definition is exactly containment of the whole centred
circle with the given norm. -/
theorem prop52_roundEnvelope_norm_iff (Ω : Set ℂ) (z : ℂ) :
    z ∈ prop52RoundEnvelope Ω ↔ ∀ w : ℂ, ‖w‖ = ‖z‖ → w ∈ Ω := by
  constructor
  · intro hz w hw
    by_cases hz0 : z = 0
    · have hw0 : w = 0 := norm_eq_zero.mp (by simpa only [hz0, norm_zero] using hw)
      subst w
      exact prop52_roundEnvelope_subset Ω (hz0 ▸ hz)
    · have hnorm : ‖w / z‖ = 1 := by rw [norm_div, hw, div_self (norm_ne_zero_iff.mpr hz0)]
      let q : Circle := ⟨w / z, mem_sphere_zero_iff_norm.mpr hnorm⟩
      have h := hz q
      have heq : (q : ℂ) * z = w := div_mul_cancel₀ w hz0
      rwa [heq] at h
  · intro hz q
    exact hz ((q : ℂ) * z) (by rw [norm_mul, q.norm_coe, one_mul])

/-- The marked norm1 is in the envelope exactly when the entire unit circle
is in the actual domain. No such containment is silently assumed. -/
theorem prop52_one_mem_roundEnvelope_iff (Ω : Set ℂ) :
    (1 : ℂ) ∈ prop52RoundEnvelope Ω ↔ sphere (0 : ℂ) 1 ⊆ Ω := by
  rw [prop52_roundEnvelope_norm_iff]
  simp only [norm_one, subset_def, mem_sphere_zero_iff_norm]

/-- The actual maximal centred round region through the normalization1.
Before eventual nondegeneracy is proved, this component may be empty. -/
def prop52MaximalRoundRegion (Ω : Set ℂ) : Set ℂ :=
  connectedComponentIn (prop52RoundEnvelope Ω) 1

theorem prop52_maximalRoundRegion_open (Ω : Set ℂ) (hΩ : IsOpen Ω) :
    IsOpen (prop52MaximalRoundRegion Ω) :=
  (prop52_roundEnvelope_open Ω hΩ).connectedComponentIn

theorem prop52_maximalRoundRegion_subset (Ω : Set ℂ) : prop52MaximalRoundRegion Ω ⊆ Ω :=
  (connectedComponentIn_subset _ _).trans (prop52_roundEnvelope_subset Ω)

/-- The based component itself contains every rotation of each of its points.
This is derived from connectedness of the rotation circle. -/
theorem prop52_maximalRoundRegion_rotations (Ω : Set ℂ) {z : ℂ}
    (hz : z ∈ prop52MaximalRoundRegion Ω) (q : Circle) :
    (q : ℂ) * z ∈ prop52MaximalRoundRegion Ω := by
  have hzE := connectedComponentIn_subset (prop52RoundEnvelope Ω) 1 hz
  let f : Circle → ℂ := fun s => (s : ℂ) * z
  have hf : Continuous f := continuous_subtype_val.mul_const z
  have hsub : range f ⊆ prop52RoundEnvelope Ω := by
    rintro w ⟨s, rfl⟩
    exact (prop52_roundEnvelope_rotation_iff Ω s z).mpr hzE
  have hzero : z ∈ range f := ⟨1, by simp only [f, Circle.coe_one, one_mul]⟩
  have horbit := (isPreconnected_range hf).subset_connectedComponentIn hzero hsub
  rw [show prop52MaximalRoundRegion Ω = connectedComponentIn (prop52RoundEnvelope Ω) z from
    connectedComponentIn_eq hz]
  exact horbit (mem_range_self q)

/-- Thus membership of the actual maximal round region depends only on norm. -/
theorem prop52_maximalRoundRegion_equal_norm (Ω : Set ℂ) {z w : ℂ}
    (hz : z ∈ prop52MaximalRoundRegion Ω) (hw : ‖w‖ = ‖z‖) :
    w ∈ prop52MaximalRoundRegion Ω := by
  by_cases hz0 : z = 0
  · have hw0 : w = 0 := norm_eq_zero.mp (by simpa only [hz0, norm_zero] using hw)
    exact hw0 ▸ hz0 ▸ hz
  · have hnorm : ‖w / z‖ = 1 := by rw [norm_div, hw, div_self (norm_ne_zero_iff.mpr hz0)]
    let q : Circle := ⟨w / z, mem_sphere_zero_iff_norm.mpr hnorm⟩
    have h := prop52_maximalRoundRegion_rotations Ω hz q
    have heq : (q : ℂ) * z = w := div_mul_cancel₀ w hz0
    rwa [heq] at h

/-- Any connected round subregion through1 lies in this constructed region.
This will give maximality for the actual centred round annulus. -/
theorem prop52_maximalRoundRegion_maximal (Ω V : Set ℂ) (hV : IsPreconnected V)
    (h1 : (1 : ℂ) ∈ V) (hfull : ∀ z ∈ V, ∀ w : ℂ, ‖w‖ = ‖z‖ → w ∈ Ω) :
    V ⊆ prop52MaximalRoundRegion Ω := by
  apply hV.subset_connectedComponentIn h1
  intro z hz
  exact (prop52_roundEnvelope_norm_iff Ω z).mpr (hfull z hz)
end MCWDClassification
