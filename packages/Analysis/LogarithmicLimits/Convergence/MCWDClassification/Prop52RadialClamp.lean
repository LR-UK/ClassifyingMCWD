module
public import MCWDClassification.Prop52NormalFamilySelection
public import Mathlib.Topology.MetricSpace.Basic

/-! Continuous radial extensions used only to select limits on the punctured
plane. A radial clamp leaves every sufficiently deep subannulus unchanged;
no holomorphic extension across either missing boundary is asserted. -/
@[expose] public section
open Set Filter Function Complex
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Radially clamp a nonzero complex point to the closed range of radii
`[a,b]`. The map is a continuous selection device, not a holomorphic map. -/
def puncturedRadialClamp (a b : ℝ) (z : ({0}ᶜ : Set ℂ)) : ℂ :=
  ((max a (min b ‖(z : ℂ)‖) / ‖(z : ℂ)‖ : ℝ) : ℂ) * z

 theorem norm_puncturedRadialClamp (a b : ℝ) (ha : 0 ≤ a)
    (z : ({0}ᶜ : Set ℂ)) :
    ‖puncturedRadialClamp a b z‖ = max a (min b ‖(z : ℂ)‖) := by
  have hz : ‖(z : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr z.2
  have hn : 0 ≤ max a (min b ‖(z : ℂ)‖) := le_trans ha (le_max_left _ _)
  simp only [puncturedRadialClamp, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (div_nonneg hn (norm_nonneg _)), div_mul_cancel₀ _ hz]

 theorem continuous_puncturedRadialClamp (a b : ℝ) : Continuous (puncturedRadialClamp a b) := by
  apply Continuous.mul
  · apply Complex.continuous_ofReal.comp
    exact (continuous_const.max (continuous_const.min continuous_subtype_val.norm)).div
      continuous_subtype_val.norm (fun z => norm_ne_zero_iff.mpr z.2)
  · exact continuous_subtype_val

 theorem puncturedRadialClamp_eq (a b : ℝ) (z : ({0}ᶜ : Set ℂ))
    (ha : a ≤ ‖(z : ℂ)‖) (hb : ‖(z : ℂ)‖ ≤ b) :
    puncturedRadialClamp a b z = z := by
  simp only [puncturedRadialClamp, min_eq_right hb, max_eq_right ha,
    div_self (norm_ne_zero_iff.mpr z.2), Complex.ofReal_one, one_mul]

/-- The clamped image stays strictly inside the indicated open annulus. -/
theorem puncturedRadialClamp_mem_annulus {a b r R : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hra : r < a) (hbR : b < R)
    (z : ({0}ᶜ : Set ℂ)) :
    r < ‖puncturedRadialClamp a b z‖ ∧ ‖puncturedRadialClamp a b z‖ < R := by
  rw [norm_puncturedRadialClamp a b ha]
  exact ⟨hra.trans_le (le_max_left _ _),
    (max_le hab (min_le_left _ _)).trans_lt hbR⟩

/-- Composing an actual annular map with the radial clamp gives a continuous
map on the entire punctured plane. -/
theorem continuous_comp_puncturedRadialClamp {a b r R : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hra : r < a) (hbR : b < R)
    {f : ℂ → ℂ} (hf : ContinuousOn f {z | r < ‖z‖ ∧ ‖z‖ < R}) :
    Continuous (fun z => f (puncturedRadialClamp a b z)) := by
  exact hf.comp_continuous (continuous_puncturedRadialClamp a b)
    (puncturedRadialClamp_mem_annulus ha hab hra hbR)

end MCWDClassification
