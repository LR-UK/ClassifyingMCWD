module
public import MCWDClassification.NearIdentityCompactInjectivity
public import MCWDClassification.DiscAutomorphismActionCompactness
public import Mathlib.Topology.Order.Compact

@[expose] public section
open Set Function Filter Metric Topology AreaDeficit.Surfaces
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- A compact subset of the open disc lies in a smaller closed disc. -/
theorem compact_disc_norm_bound (K : Set unitDisc) (hK : IsCompact K) :
    ∃ r : ℝ, r < 1 ∧ ∀ z ∈ K, ‖(z : ℂ)‖ ≤ r := by
  by_cases hne : K.Nonempty
  · obtain ⟨a, ha, hmax⟩ := hK.exists_isMaxOn hne
      (continuous_subtype_val.norm.continuousOn)
    exact ⟨‖(a : ℂ)‖, mem_ball_zero_iff.mp a.property, hmax⟩
  · exact ⟨0, zero_lt_one, fun z hz => (hne ⟨z, hz⟩).elim⟩

/--Source: source/MCWD.pdf.               
                                                                          
                                                                       -/
theorem eventually_deck_eq_of_nearIdentity_equal_images
    (g : ℕ → ℂ → ℂ)
    (hg : ∀ n, DifferentiableOn ℂ (g n) (ball (0 : ℂ) 1))
    (hlim : TendstoLocallyUniformlyOn g id atTop (ball (0 : ℂ) 1))
    (e : ℕ → DiscAut) (e₀ : DiscAut) (he : Tendsto e atTop (𝓝 e₀))
    (K : Set unitDisc) (hK : IsCompact K) (x y : ℕ → unitDisc)
    (hx : ∀ n, x n ∈ K) (hy : ∀ n, y n ∈ K)
    (heq : ∀ᶠ n in atTop, g n ((e n).val (x n) : ℂ) = g n (y n : ℂ)) :
    ∀ᶠ n in atTop, (e n).val (x n) = y n := by
  let A : Set DiscAut := insert e₀ (range e)
  have hA : IsCompact A := he.isCompact_insert_range
  let M : Set unitDisc := K ∪
    (fun p : DiscAut × unitDisc => p.1.val p.2) '' (A ×ˢ K)
  have hM : IsCompact M := hK.union ((hA.prod hK).image continuous_discAut_apply)
  obtain ⟨r, hr, hbound⟩ := compact_disc_norm_bound M hM
  have hxe : ∀ n, (e n).val (x n) ∈ M := by
    intro n
    exact Or.inr ⟨(e n, x n), ⟨Or.inr ⟨n, rfl⟩, hx n⟩, rfl⟩
  have hye : ∀ n, y n ∈ M := fun n => Or.inl (hy n)
  have H := eventually_eq_of_nearIdentity_equal_images g hg hlim hr
    (fun n => ((e n).val (x n) : ℂ)) (fun n => (y n : ℂ))
    (Eventually.of_forall fun n => mem_closedBall_zero_iff.mpr (hbound _ (hxe n)))
    (Eventually.of_forall fun n => mem_closedBall_zero_iff.mpr (hbound _ (hye n))) heq
  exact H.mono (fun n hn => Subtype.ext hn)

/--Source: source/MCWD.pdf.              -/
theorem eventually_deck_eq_of_nearIdentity_of_bounded
    (g : ℕ → ℂ → ℂ)
    (hg : ∀ n, DifferentiableOn ℂ (g n) (ball (0 : ℂ) 1))
    (hlim : TendstoLocallyUniformlyOn g id atTop (ball (0 : ℂ) 1))
    (e : ℕ → DiscAut) (e₀ : DiscAut) (he : Tendsto e atTop (𝓝 e₀))
    (x y : ℕ → unitDisc) (R : ℝ)
    (hx : ∀ n, RiemannDynamics.hyperbolicDistDisk 0 (x n : ℂ) ≤ R)
    (hy : ∀ n, RiemannDynamics.hyperbolicDistDisk 0 (y n : ℂ) ≤ R)
    (heq : ∀ᶠ n in atTop, g n ((e n).val (x n) : ℂ) = g n (y n : ℂ)) :
    ∀ᶠ n in atTop, (e n).val (x n) = y n :=
  eventually_deck_eq_of_nearIdentity_equal_images g hg hlim e e₀ he _
    (disc_sublevel_isCompact discZero R) x y hx hy heq

end MCWDClassification
