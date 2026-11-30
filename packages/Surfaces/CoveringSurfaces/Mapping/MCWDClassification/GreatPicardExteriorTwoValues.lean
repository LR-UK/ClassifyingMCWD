module
public import MCWDClassification.GreatPicardPuncturedDiscZeroOne
@[expose] public section
noncomputable section
open Set Filter Metric Function Complex
open scoped Topology
namespace MCWDClassification

/-- Great Picard's punctured-disc extension with ANY two distinct omitted
finite values, derived by the ordinary invertible affine target change. -/
theorem meromorphicAt_zero_of_holomorphic_punctured_ball_two_omitted_values
    (f : ℂ → ℂ) {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball 0 R \ {0}))
    {a b : ℂ} (hab : a ≠ b)
    (ha : ∀ z ∈ ball (0 : ℂ) R \ {0},f z ≠ a)
    (hb : ∀ z ∈ ball (0 : ℂ) R \ {0},f z ≠ b) : MeromorphicAt f 0 := by
  have hba : b-a ≠ 0 := sub_ne_zero.mpr hab.symm
  let g : ℂ → ℂ := fun z => (f z-a)/(b-a)
  have hg : DifferentiableOn ℂ g (ball 0 R \ {0}) := (hf.sub_const a).div_const (b-a)
  have hg0 : ∀ z ∈ ball (0 : ℂ) R \ {0},g z ≠ 0 :=
    fun z hz => div_ne_zero (sub_ne_zero.mpr (ha z hz)) hba
  have hg1 : ∀ z ∈ ball (0 : ℂ) R \ {0},g z ≠ 1 := by
    intro z hz he
    exact hb z hz (sub_left_inj.mp ((div_eq_one_iff_eq hba).mp he))
  have hm := meromorphicAt_zero_of_holomorphic_punctured_ball_omits_zero_one g hR hg hg0 hg1
  have hh : MeromorphicAt (fun z => g z*(b-a)+a) 0 :=
    (hm.fun_mul (MeromorphicAt.const (b-a) 0)).fun_add (MeromorphicAt.const a 0)
  have he : (fun z => g z*(b-a)+a) = f := by
    funext z
    dsimp [g]
    rw [div_mul_cancel₀ _ hba,sub_add_cancel]
  rwa [he] at hh

/-- The actual isolated-INFINITY form: a holomorphic map on a WHOLE
exterior omitting two distinct finite values extends meromorphically at
infinity. The punctured disc and its positive radius are constructed from
source inversion; no extension or essential-singularity input is assumed. -/
theorem meromorphic_inverse_zero_of_exterior_two_omitted_values
    (f : ℂ → ℂ) {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (closedBall (0 : ℂ) R)ᶜ)
    {a b : ℂ} (hab : a ≠ b)
    (ha : ∀ z ∈ (closedBall (0 : ℂ) R)ᶜ,f z ≠ a)
    (hb : ∀ z ∈ (closedBall (0 : ℂ) R)ᶜ,f z ≠ b) :
    MeromorphicAt (fun z : ℂ => f z⁻¹) 0 := by
  have hρ : 0 < R⁻¹ := inv_pos.mpr hR
  have hMap : MapsTo (fun z : ℂ => z⁻¹) (ball 0 R⁻¹ \ {0}) (closedBall (0 : ℂ) R)ᶜ := by
    intro z hz
    have hzne : z ≠ 0 := hz.2
    have hzpos := norm_pos_iff.mpr hzne
    have hzn : ‖z‖ < R⁻¹ := mem_ball_zero_iff.mp hz.1
    have hi : R < ‖z⁻¹‖ := by
      rw [norm_inv]
      simpa only [inv_inv] using inv_strictAnti₀ hzpos hzn
    exact fun h => (not_le_of_gt hi) (mem_closedBall_zero_iff.mp h)
  have hInv : DifferentiableOn ℂ (fun z : ℂ => f z⁻¹) (ball 0 R⁻¹ \ {0}) := by
    intro z hz
    have hh := hf.differentiableAt (isClosed_closedBall.isOpen_compl.mem_nhds (hMap hz))
    exact (hh.comp z (differentiableAt_inv (show z ≠ 0 from hz.2))).differentiableWithinAt
  exact meromorphicAt_zero_of_holomorphic_punctured_ball_two_omitted_values
    (fun z : ℂ => f z⁻¹) hρ hInv hab
    (fun z hz => ha _ (hMap hz)) (fun z hz => hb _ (hMap hz))

end MCWDClassification
