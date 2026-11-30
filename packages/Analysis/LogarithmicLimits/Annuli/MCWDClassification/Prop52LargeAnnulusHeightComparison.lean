module
public import MCWDClassification.Prop52UniformAnnularWinding
public import MCWDClassification.Prop52AnnularStripPeriodWinding
public import MCWDClassification.Prop52NormalizedCoreRescaling

/-! LARGE-source annular modulus comparison sufficient for the classical
fixed-loss inscription proof. The integer period is constructed and proved
nonzero from the actual separated normalized core; no nonzero-period or
modulus inequality is an input. -/
@[expose] public section
open Set Metric Function Complex unitInterval
noncomputable section
namespace MCWDClassification
open RiemannDynamics

/-- One uniform collar threshold suffices for the annular height comparison.
The displayed smallness condition is the explicit sufficiently-large-source
condition, since its radius is exp(-pi*H). -/
theorem exists_large_round_annulus_height_comparison :
    ∃ M : ℝ, 4 < M ∧ ∀ (f : ℂ → ℂ) (H K : ℝ),
      0 < H → 0 < K → Real.exp (-(2*Real.pi)*(H/2))*M < 1 →
      DifferentiableOn ℂ f {z | Real.exp (-(2*Real.pi)*H) < ‖z‖ ∧ ‖z‖ < 1} →
      InjOn f {z | Real.exp (-(2*Real.pi)*H) < ‖z‖ ∧ ‖z‖ < 1} →
      MapsTo f {z | Real.exp (-(2*Real.pi)*H) < ‖z‖ ∧ ‖z‖ < 1}
        {z | Real.exp (-(2*Real.pi)*K) < ‖z‖ ∧ ‖z‖ < 1} →
      (0 : ℂ) ∈ TauCeti.filledHull (f '' sphere (0 : ℂ) (Real.exp (-(2*Real.pi)*(H/2)))) →
      H ≤ K := by
  obtain ⟨M,hM,hindex⟩ := exists_uniform_annular_nonzero_core_winding
  have hM₀ : 0 < M := lt_trans (by norm_num) hM
  have hM₁ : 1 < M := lt_trans (by norm_num) hM
  refine ⟨M,hM,?_⟩
  intro f H K hH hK hsmall hf hi hm hsep
  let ρ := Real.exp (-(2*Real.pi)*(H/2))
  have hρ : 0 < ρ := Real.exp_pos _
  have hα : Real.exp (-(2*Real.pi)*H) = ρ*ρ := by
    dsimp [ρ]
    rw [← Real.exp_add]
    congr 1
    ring
  have hlower : Real.exp (-(2*Real.pi)*H) < ρ/M := by
    apply (lt_div_iff₀ hM₀).mpr
    rw [hα]
    have hh := mul_lt_mul_of_pos_left hsmall hρ
    nlinarith
  have hne : ∀ z, Real.exp (-(2*Real.pi)*H) < ‖z‖ → ‖z‖ < 1 → f z ≠ 0 := by
    intro z hz hz' hzero
    have hp := (hm ⟨hz,hz'⟩).1
    rw [hzero,norm_zero] at hp
    exact (Real.exp_pos _).not_gt hp
  have hdata := normalized_core_rescaling_data M hM₁ f
    (Real.exp (-(2*Real.pi)*H)) 1 ρ hρ hlower hsmall hf hi hne hsep
  let g : ℂ → ℂ := fun z => (f (ρ : ℂ))⁻¹*f ((ρ : ℂ)*z)
  obtain ⟨F,hF,hFm,hcover,j,hper⟩ := exists_strip_lift_round_annulus_map f H K hH hK hf hm
  obtain ⟨γ,hγ,hwind⟩ := exists_normalized_core_loop_winding_eq_strip_period
    f F H (H/2) (half_pos hH) (by linarith) hF hcover j hper
  have hgmodel : ∀ t : I, γ t = g (Complex.exp (2*Real.pi*Complex.I*(t : ℝ))) := by
    intro t
    rw [hγ t]
    change f ((ρ : ℂ)*Complex.exp (2*Real.pi*Complex.I*(t : ℝ))) / f (ρ : ℂ) = _
    dsimp only [g]
    rw [div_eq_mul_inv,mul_comm]
  have hj : j ≠ 0 := by
    intro hj0
    have hn := hindex g hdata.1 hdata.2.1 hdata.2.2.1 hdata.2.2.2.1 hdata.2.2.2.2 γ hgmodel
    exact hn (hwind.trans hj0)
  exact strip_height_le_of_nonzero_integer_period hH hK hF hFm j hj hper

end MCWDClassification
