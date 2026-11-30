module
public import MCWDClassification.Prop52ActualOrbitHeights
public import MCWDClassification.Prop52SmallReturnParameters

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- Actual geometric input extracted from a thin noncontracting system:
the same harmonic/limit coordinate supplies bounded orbit lifts with
uniformly convergent normalised heights and oriented small deck returns
whose translation shifts tend to zero. No convergence of heights or return
parameters is assumed. The shifts are still in the retained semiconjugacy
coordinate, not yet the periods of the varying full-disc coordinates. -/
theorem prop52_exists_actual_orbit_height_and_return_setup
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    ∃ (G : ℕ → unitDisc → unitDisc) (H : ClosedSubgroup DiscAut)
      (c : C(unitDisc, ℂ)) (u : ∀ n, C(F.U n, ℝ))
      (A : AnnularCoordinateData P G H c),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c ∧
      (∀ n, RiemannDynamics.MHarmonicOn (u n) univ) ∧
      (∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im) ∧
      (∀ n x, u n x = u (n + 1) (F.map n x)) ∧ 0 < u 0 z ∧
      (∀ K : Set (F.U 0), IsCompact K →
        ∃ R : ℝ, 0 < R ∧
          (∀ n x, x ∈ K → ∃ a : unitDisc,
            RiemannDynamics.hyperbolicDistDisk 0 (a : ℂ) ≤ R ∧
            (P.cover n).projection a = F.orbit x n) ∧
          ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K, ∀ a : unitDisc,
            RiemannDynamics.hyperbolicDistDisk 0 (a : ℂ) ≤ R →
            (P.cover n).projection a = F.orbit x n →
            |((c a).im / u 0 z - 1) - (u 0 x / u 0 z - 1)| < ε) ∧
      ∃ (γ : ∀ n, discDeckGroup (P.cover (n + A.cutoff))) (t : ℕ → ℝ),
        (∀ n, γ n = A.deck n ∨ γ n = (A.deck n)⁻¹) ∧
        (∀ n, γ n ≠ 1) ∧ (∀ᶠ n in atTop, 0 < t n) ∧
        Tendsto t atTop (𝓝 0) ∧
        ∀ n a, c (G (n + A.cutoff) ((γ n).val.val a)) =
          c (G (n + A.cutoff) a) + (t n : ℂ) := by
  obtain ⟨G, H, c, u, D, hmodel, hc, hu, hh, ho, hrec, hnon, hdist, hconst, hbands⟩ :=
    P.exists_regular_compact_orbit_saturations_with_model hF hthin
  obtain ⟨A⟩ := hmodel
  refine ⟨G, H, c, u, A, hc, hh, hu, hrec, ?_, ?_,
    A.prop52_oriented_small_return_parameters⟩
  · rw [A.prop52_base_height_eq u hu hrec]
    exact A.prop52_coordinate_im_pos discZero
  · intro K hK
    exact A.prop52_compact_orbit_lift_heights u hu hrec K hK

end MCWDClassification.PreferredDiscLift