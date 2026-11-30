module
public import MCWDClassification.Prop52DiscLimitLocalBoundedness

@[expose] public section
open Set Filter Metric Function Complex OnePoint
open scoped Topology
noncomputable section
namespace MCWDClassification
open NoWanderingDomains

/-- The finite punctured-disc spherical limit extends to the SAME full
complex limit, with value zero at the origin. Pointwise convergence at zero
and the checked Tau Ceti local-boundedness endpoint replace a new removable
singularity proof. -/
theorem prop52_full_disc_limit_of_finite_spherical_limit
    (f : ℕ → ℂ → ℂ) (hf : ∀ n, DifferentiableOn ℂ (f n) (ball 0 1))
    (h0 : ∀ n, f n 0 = 0)
    (g : C(((ball (0 : ℂ) 1 \ {0}) : Set ℂ), ℂ̂))
    (hconv : TendstoLocallyUniformly
      (fun n (z : ((ball (0 : ℂ) 1 \ {0}) : Set ℂ)) => ((f n z : ℂ) : ℂ̂)) g atTop)
    (hfinite : ∀ z, g z ≠ ∞) :
    ∃ q : ℂ → ℂ, DifferentiableOn ℂ q (ball 0 1) ∧ q 0 = 0 ∧
      TendstoLocallyUniformlyOn f q atTop (ball 0 1) ∧
      ∀ z : ((ball (0 : ℂ) 1 \ {0}) : Set ℂ), ((q z : ℂ) : ℂ̂) = g z := by
  classical
  let U : Set ℂ := ball 0 1 \ {0}
  have hU : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  let q : ℂ → ℂ := fun z => if hz : z ∈ U then chartFiniteMap (g ⟨z,hz⟩) else 0
  have hqread (z : U) : q z = chartFiniteMap (g z) := by
    simp only [q,dite_eq_left z.2]
    rfl
  have hh := prop52_finiteChart_locallyUniform_on_open hU
    (F := fun n z => ((f n z : ℂ) : ℂ̂)) g hconv hfinite
  have hpunct : TendstoLocallyUniformlyOn f q atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    exact hh.congr_right (fun z => (hqread z).symm)
  have hb := prop52_locallyBounded_disc_of_punctured_convergence f q hf hpunct
  have hq0 : q 0 = 0 := by
    have hzero : (0 : ℂ) ∉ U := fun hz => hz.2 rfl
    simp only [q,dite_eq_right hzero]
  have hpoint : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n => f n z) atTop (𝓝 (q z)) := by
    intro z hz
    by_cases hz0 : z = 0
    · subst z
      simpa only [h0,hq0] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
    · exact hpunct.tendsto_at ⟨hz,hz0⟩
  have hfull := External.TauCeti.tendstoLocallyUniformlyOn_of_isLocallyBoundedOn_of_forall_tendsto
    isOpen_ball hf hb hpoint
  refine ⟨q,hfull.differentiableOn (.of_forall hf) isOpen_ball,hq0,hfull,?_⟩
  intro z
  rw [hqread]
  cases hp : g z with
  | infty => exact False.elim (hfinite z hp)
  | coe a => rfl
end MCWDClassification
