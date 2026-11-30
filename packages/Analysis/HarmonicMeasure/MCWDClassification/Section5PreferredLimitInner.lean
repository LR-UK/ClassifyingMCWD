module
public import MCWDClassification.Section5InnerTailLimits
public import MCWDClassification.Section5ProperIterateBoundary

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Complex AreaDeficit.Surfaces MeasureTheory
open scoped Topology Manifold ContDiff
noncomputable section
namespace MCWDClassification

/-- The preferred limit maps in the proper case are inner. This is the
Ferreira Theorem 1.1 step of Theorem 5.5, specialised to the paper's actual
compatible preferred limits. Prefix boundary norms come from the proved
proper-iterate/end theorem, and Lemma 4.1 supplies the near-identity tails. -/
theorem PreferredDiscLift.ae_unimodular_radial_limits_of_preferred_limits
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin)
    (hp : ∀ n, IsProperMap (F.map n))
    (G : ℕ → ℂ → ℂ)
    (hGhol : ∀ k, DifferentiableOn ℂ (G k) (ball 0 1))
    (hGmap : ∀ k, MapsTo (G k) (ball (0 : ℂ) 1) (ball 0 1))
    (hcompat : ∀ k (x : unitDisc), G k x = G (k + 1) (P.map k x : ℂ))
    (hTail : TendstoLocallyUniformlyOn G id atTop (ball (0 : ℂ) 1)) (k : ℕ) :
    ∀ᵐ θ : ℝ, ∃ w : ℂ, ‖w‖ = 1 ∧
      Tendsto (fun r : Ico (0 : ℝ) 1 => G k ((r : ℂ) * circleMap 0 1 θ))
        radialApproach (𝓝 w) := by
  have hshift : Tendsto (fun n : ℕ => k + n) atTop atTop :=
    (show StrictMono (fun n : ℕ => k + n) from
      fun i j h => Nat.add_lt_add_left h k).tendsto_atTop
  have hTail' : TendstoLocallyUniformlyOn (fun n => G (k + n)) id atTop (ball (0 : ℂ) 1) := by
    intro U hU x hx
    obtain ⟨t, ht, h⟩ := hTail U hU x hx
    exact ⟨t, ht, hshift.eventually h⟩
  apply inner_radial_limits_of_pointed_tail_factorizations
    (fun n => liftedDiscIterate P.map k n)
    (fun n => (P.pointed_lifted_iterate k n).1)
    (fun n => (P.pointed_lifted_iterate k n).2)
    (fun n => P.ae_radial_norm_one_of_thin_proper_iterate hF hthin hp k n)
    (fun n => G (k + n)) hTail' (G k) (hGhol k)
    (fun x hx => (mem_ball_zero_iff.mp (hGmap k hx)).le)
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    exact (ih x).trans (hcompat (k + n) (liftedDiscIterate P.map k n x))

end MCWDClassification
