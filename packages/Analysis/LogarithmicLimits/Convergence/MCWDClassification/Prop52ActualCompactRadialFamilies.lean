module
public import MCWDClassification.Prop52ActualCompactRadialModels
public import MCWDClassification.Prop52RadialPeriodLimit

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold ENNReal
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

/-- Retain the actual compact-coordinate radial models after one finite
shift, with SAME uniform harmonic margins and positive shrinking periods.
The annuli/models are constructed, not supplied as new source hypotheses. -/
theorem exists_actual_compact_radial_families
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    (C : Prop52FullCoordinateData A) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (K : Set ℂ) (hK : IsCompact K) (hKc : Convex ℝ K)
    (hKt : K ⊆ (retainedPlaneChart A hc).target) (h0K : (0 : ℂ) ∈ K) :
    ∃ (M : ℕ) (l r δ : ℝ) (B : ∀ n, TopologicalSpace.Opens (F.U (n + M + A.cutoff)))
      (t : ℕ → ℝ) (e : ∀ n, OpenPartialHomeomorph (B n) ℂ),
      0 < δ ∧ (l < (c discZero).im ∧ (c discZero).im < r) ∧
      (∀ n, 0 < t n ∧
        (B n : Set (F.U (n + M + A.cutoff))) = connectedComponentIn
          ((u (n + M + A.cutoff)) ⁻¹' Ioo l r) (F.orbit z (n + M + A.cutoff)) ∧
        F.orbit z (n + M + A.cutoff) ∈ B n ∧
        (∀ ζ ∈ K, C.fullPoint (n + M) ζ ∈ B n ∧
          l + δ ≤ u (n + M + A.cutoff) (C.fullPoint (n + M) ζ) ∧
          u (n + M + A.cutoff) (C.fullPoint (n + M) ζ) ≤ r - δ) ∧
        (e n).source = univ ∧
        (e n).target = {w : ℂ | Real.exp (-(2 * Real.pi / t n) * (r - l)) < ‖w‖ ∧ ‖w‖ < 1} ∧
        (∀ x : B n, ‖e n x‖ = Real.exp (-(2 * Real.pi / t n) * (u (n + M + A.cutoff) x - l))) ∧
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (e n) (e n).source ∧
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (e n).symm (e n).target) ∧
      Tendsto t atTop (𝓝 0) := by
  obtain ⟨l, r, δ, B, hδ, h0, hdata, hmod⟩ :=
    C.exists_actual_compact_enclosing_radial_models hc u hu K hK hKc hKt h0K
  obtain ⟨M, hM⟩ := eventually_atTop.mp hdata
  have hchoice (n : ℕ) := (hM (n+M) (by omega)).2.2.2.2.2
  choose t e ht heS heT heNorm heHol heInv heMod using hchoice
  let B' n := B (n + M)
  have hmod' : Tendsto (fun n => conformalAnnulusModulus (B' n)) atTop (𝓝 ⊤) :=
    hmod.comp (tendsto_add_atTop_nat M)
  have htlim : Tendsto t atTop (𝓝 0) := by
    apply prop52_period_tendsto_zero_of_modulus (r-l) (by linarith [h0.1, h0.2]) t
      (.of_forall ht)
    exact hmod'.congr' (.of_forall heMod)
  refine ⟨M, l, r, δ, B', t, e, hδ, h0, ?_, htlim⟩
  intro n
  have hn := hM (n+M) (by omega)
  exact ⟨ht n, hn.2.1, hn.2.2.1, hn.2.2.2.2.1,
    heS n, heT n, heNorm n, heHol n, heInv n⟩
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData
