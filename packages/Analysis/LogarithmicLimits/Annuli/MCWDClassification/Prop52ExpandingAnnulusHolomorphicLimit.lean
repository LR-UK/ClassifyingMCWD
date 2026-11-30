module
public import MCWDClassification.Prop52ExpandingAnnulusInjectiveLimit

/-! Local Weierstrass transport on expanding annular domains. -/
@[expose] public section
open Set Filter Metric Complex
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Actual locally uniform complex limits are holomorphic throughout the
punctured plane, even though each approximant is only defined holomorphically
on its own expanding annulus. -/
theorem differentiableOn_limit_expanding_annuli
    (f : ℕ → ℂ → ℂ) (r a b R : ℕ → ℝ)
    (hr : ∀ n, r n < a n) (hR : ∀ n, b n < R n)
    (hat : Tendsto a atTop (𝓝 0)) (hbt : Tendsto b atTop atTop)
    (hf : ∀ n, DifferentiableOn ℂ (f n) {z | r n < ‖z‖ ∧ ‖z‖ < R n})
    {G : ℂ → ℂ} (hconv : TendstoLocallyUniformlyOn f G atTop ({0}ᶜ : Set ℂ)) :
    DifferentiableOn ℂ G ({0}ᶜ : Set ℂ) := by
  intro z hz
  have hz₀ : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let l := ‖z‖ / 2
  let u := ‖z‖ + 1
  have hl : 0 < l := half_pos hz₀
  let U : Set ℂ := {w | l < ‖w‖ ∧ ‖w‖ < u}
  have hUo : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hzU : z ∈ U := by
    change ‖z‖ / 2 < ‖z‖ ∧ ‖z‖ < ‖z‖ + 1
    constructor <;> linarith
  have hUD : U ⊆ ({0}ᶜ : Set ℂ) := fun w hw => norm_pos_iff.mp (hl.trans hw.1)
  have hev : ∀ᶠ n in atTop, DifferentiableOn ℂ (f n) U := by
    filter_upwards [(tendsto_order.mp hat).2 l hl,
      hbt.eventually (eventually_gt_atTop u)] with n hn hn'
    exact (hf n).mono (fun w hw =>
      ⟨(hr n).trans (hn.trans hw.1), hw.2.trans (hn'.trans (hR n))⟩)
  exact ((hconv.mono hUD).differentiableOn hev hUo).differentiableAt
    (hUo.mem_nhds hzU) |>.differentiableWithinAt

end MCWDClassification
