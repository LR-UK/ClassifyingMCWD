module
/- Retained complete source from WanderingDynamics (local source snapshot), Apache-2.0.
Only module exposure/import paths and Lean compatibility adapted here.
See audit/references/TheoremAEntirePropagationReuse_2026-11-07.json. -/
public import ComplexDynamics.BoundedNormality
public import FunctionTheory.Conformal.SchottkySelection
public import FunctionTheory.RiemannSphere.Basic

@[expose] public section
set_option backward.isDefEq.respectTransparency false

open Set Filter Function Metric
open scoped Topology
namespace WanderingDynamics
set_option autoImplicit false

/-- Normal sequences stay normal after a uniformly continuous change of target. -/
theorem normalSequenceOn_comp_uniformContinuous
    {X Y Z : Type*} [TopologicalSpace X] [UniformSpace Y] [UniformSpace Z]
    {F : ℕ → X → Y} {U : Set X} {H : Y → Z}
    (hF : ComplexDynamics.IsNormalSequenceOn F U) (hH : UniformContinuous H) :
    ComplexDynamics.IsNormalSequenceOn (fun n z => H (F n z)) U := by
  intro φ hφ
  obtain ⟨ψ,hψ,g,hg⟩ := hF φ hφ
  exact ⟨ψ,hψ,H ∘ g,hH.comp_tendstoLocallyUniformly hg⟩

/-- Normality depends only on the values in the specified domain. -/
theorem normalSequenceOn_congrOn
    {X Y : Type*} [TopologicalSpace X] [UniformSpace Y]
    {F G : ℕ → X → Y} {U : Set X}
    (hF : ComplexDynamics.IsNormalSequenceOn F U)
    (hFG : ∀ n z, z∈U → F n z=G n z) :
    ComplexDynamics.IsNormalSequenceOn G U := by
  intro φ hφ
  obtain ⟨ψ,hψ,g,hg⟩ := hF φ hφ
  refine ⟨ψ,hψ,g,?_⟩
  have heq : (fun n (z : U) => G (φ (ψ n)) z)=(fun n (z : U) => F (φ (ψ n)) z) := by
    funext n z
    exact (hFG _ _ z.property).symm
  rwa [heq]

/-- Sphere-valued normality of reciprocals gives normality of the original
nonvanishing functions, including when a subsequential limit is infinity. -/
theorem normalSequenceOn_of_normal_inverse {F : ℕ → ℂ → ℂ} {U : Set ℂ}
    (hzero : ∀ n z, z∈U → F n z≠0)
    (hF : ComplexDynamics.IsNormalSequenceOn
      (fun n z => (((F n z)⁻¹ : ℂ) : ComplexDynamics.RiemannSphere)) U) :
    ComplexDynamics.IsNormalSequenceOn (fun n z => (F n z : ComplexDynamics.RiemannSphere)) U := by
  have hInv : UniformContinuous (fun w : ComplexDynamics.RiemannSphere => w⁻¹) :=
    CompactSpace.uniformContinuous_of_continuous _root_.RiemannSphere.continuous_inv
  apply normalSequenceOn_congrOn (normalSequenceOn_comp_uniformContinuous hF hInv)
  intro n z hz
  rw [_root_.RiemannSphere.inv_coe (inv_ne_zero (hzero n z hz)),inv_inv]

/-- The local omitted-values Montel theorem, stated using the same
sphere-valued normality predicate as the project's Fatou set. -/
theorem normalSequenceOn_of_omits_zero_one_on_disc
    {F : ℕ → ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0<r)
    (hF : ∀ n, AnalyticOnNhd ℂ (F n) (ball c r))
    (hzero : ∀ n z, z∈ball c r → F n z≠0)
    (hone : ∀ n z, z∈ball c r → F n z≠1) :
    ComplexDynamics.IsNormalSequenceOn (fun n z => (F n z : ComplexDynamics.RiemannSphere))
      (ball c (r/4)) := by
  have hhalf : ball c (r/2) ⊆ ball c r := ball_subset_ball (by linarith)
  have hquarter : ball c (r/4) ⊆ closedBall c ((r/2)/2) := by
    rw [show (r/2)/2=r/4 by ring]
    exact ball_subset_closedBall
  have hsmall : ball c (r/4) ⊆ ball c r := ball_subset_ball (by linarith)
  have hM : 0<FunctionTheory.schottkyZeroOneMajorant 1 (1/2) := by
    unfold FunctionTheory.schottkyZeroOneMajorant FunctionTheory.schottkyMajorant
    positivity
  intro φ hφ
  obtain ⟨σ,hσ,hbound⟩ := FunctionTheory.exists_bounded_subsequence_or_inverse_on_disc hr
    (fun n => hF (φ n)) (fun n => hzero (φ n)) (fun n => hone (φ n))
  have hnormal : ComplexDynamics.IsNormalSequenceOn
      (fun n z => (F (φ (σ n)) z : ComplexDynamics.RiemannSphere)) (ball c (r/4)) := by
    rcases hbound with hb | hb
    · exact (ComplexDynamics.isNormalSequenceOn_spherical_of_bounded_on_ball (half_pos hr) hM
        (fun n => ((hF (φ (σ n))).mono hhalf).differentiableOn) hb).mono hquarter
    · have hG : ∀ n, DifferentiableOn ℂ (fun z => (F (φ (σ n)) z)⁻¹) (ball c (r/2)) := by
        intro n
        exact (((hF (φ (σ n))).inv (hzero (φ (σ n)))).mono hhalf).differentiableOn
      have H := (ComplexDynamics.isNormalSequenceOn_spherical_of_bounded_on_ball
        (half_pos hr) hM hG hb).mono hquarter
      exact normalSequenceOn_of_normal_inverse (fun n z hz => hzero _ _ (hsmall hz)) H
  obtain ⟨ψ,hψ,g,hg⟩ := hnormal id strictMono_id
  refine ⟨σ ∘ ψ,hσ.comp hψ,g,?_⟩
  simpa only [Function.comp_def,id_eq] using hg

/-- The local Montel theorem for any two distinct omitted finite values. -/
theorem normalSequenceOn_of_two_omitted_values_on_disc
    {F : ℕ → ℂ → ℂ} {c a b : ℂ} {r : ℝ} (hr : 0<r) (hab : a≠b)
    (hF : ∀ n, AnalyticOnNhd ℂ (F n) (ball c r))
    (ha : ∀ n z, z∈ball c r → F n z≠a)
    (hb : ∀ n z, z∈ball c r → F n z≠b) :
    ComplexDynamics.IsNormalSequenceOn (fun n z => (F n z : ComplexDynamics.RiemannSphere))
      (ball c (r/4)) := by
  have hba : b-a≠0 := sub_ne_zero.mpr hab.symm
  let G := fun n z => (F n z-a)/(b-a)
  have hG : ∀ n, AnalyticOnNhd ℂ (G n) (ball c r) :=
    fun n => ((hF n).sub analyticOnNhd_const).div analyticOnNhd_const (fun _ _ => hba)
  have hG0 : ∀ n z, z∈ball c r → G n z≠0 := by
    intro n z hz
    exact div_ne_zero (sub_ne_zero.mpr (ha n z hz)) hba
  have hG1 : ∀ n z, z∈ball c r → G n z≠1 := by
    intro n z hz H
    have heq : F n z-a=b-a := (div_eq_one_iff_eq hba).mp H
    exact hb n z hz (sub_left_inj.mp heq)
  have hn := normalSequenceOn_of_omits_zero_one_on_disc hr hG hG0 hG1
  let e : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ (b-a) hba).trans (Homeomorph.addRight a)
  let E : ComplexDynamics.RiemannSphere ≃ₜ ComplexDynamics.RiemannSphere := e.onePointCongr
  have hE : UniformContinuous E := CompactSpace.uniformContinuous_of_continuous E.continuous
  apply normalSequenceOn_congrOn (normalSequenceOn_comp_uniformContinuous hn hE)
  intro n z hz
  change ((b-a)*((F n z-a)/(b-a))+a : ℂ)=(F n z : ComplexDynamics.RiemannSphere)
  congr 1
  field_simp
  ring

end WanderingDynamics
