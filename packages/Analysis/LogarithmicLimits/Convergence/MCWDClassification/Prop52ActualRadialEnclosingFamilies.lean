module
public import MCWDClassification.Prop52RadialPeriodLimit

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold ENNReal
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

/-- Actual enclosing annuli with their SAME harmonic radial coordinates,
positive periods tending to0 and diverging moduli, all retained after one
harmless finite shift. None of these geometric data are additional inputs. -/
theorem exists_actual_radial_enclosing_families
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    (C : Prop52FullCoordinateData A) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im) :
    ∃ (N : ℕ) (l r : ℝ) (B : ∀ n, TopologicalSpace.Opens (F.U (n + N + A.cutoff)))
      (t : ℕ → ℝ) (e : ∀ n, OpenPartialHomeomorph (B n) ℂ),
      (l < (c discZero).im ∧ (c discZero).im < r) ∧
      (∀ n, 0 < t n ∧ IsConnected (B n : Set (F.U (n + N + A.cutoff))) ∧
        (B n : Set (F.U (n + N + A.cutoff))) = connectedComponentIn
          ((u (n + N + A.cutoff)) ⁻¹' Ioo l r) (F.orbit z (n + N + A.cutoff)) ∧
        F.orbit z (n + N + A.cutoff) ∈ B n ∧
        range (fun s : ℝ => (P.cover (n + N + A.cutoff)).projection (C.realLift (n + N) s)) ⊆ B n ∧
        (e n).source = univ ∧
        (e n).target = {w : ℂ | Real.exp (-(2 * Real.pi / t n) * (r - l)) < ‖w‖ ∧ ‖w‖ < 1} ∧
        (∀ x : B n, ‖e n x‖ = Real.exp (-(2 * Real.pi / t n) * (u (n + N + A.cutoff) x - l))) ∧
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (e n) (e n).source ∧
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (e n).symm (e n).target ∧
        conformalAnnulusModulus (B n) = ENNReal.ofReal ((r - l) / t n)) ∧
      Tendsto (fun n => conformalAnnulusModulus (B n)) atTop (𝓝 ⊤) ∧
      Tendsto t atTop (𝓝 0) := by
  obtain ⟨S, a, b, l, r, hS, hSc, hSΩ, hab, hlr, hrect, h0S⟩ :=
    A.prop52_exists_retained_rectangle_around_zero
  obtain ⟨B, hB, hmod⟩ := C.exists_enclosing_annuli_for_actual_fundamental_curves hc u hu
    S hS hSc hSΩ a b l r hab hrect hlr h0S
  have h0 : l < (c discZero).im ∧ (c discZero).im < r := by
    rw [hrect] at h0S
    exact ⟨h0S.2.2.1, h0S.2.2.2⟩
  have hcomponent : ∀ᶠ n in atTop, (B n : Set (F.U (n + A.cutoff))) = connectedComponentIn
      ((u (n + A.cutoff)) ⁻¹' Ioo l r) (F.orbit z (n + A.cutoff)) := hB.mono fun _ hn => hn.2.2.2.2
  have hradial := A.prop52_actual_enclosing_components_full_radial_coordinates hc u hu
    S hS hSc hSΩ a b l r hab hrect hlr h0S B hcomponent
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hB.and hradial)
  have hchoice (n : ℕ) := (hN (n + N) (by omega)).2
  choose t e ht heS heT heNorm heHol heiHol heMod using hchoice
  let B' n := B (n + N)
  have hmod' : Tendsto (fun n => conformalAnnulusModulus (B' n)) atTop (𝓝 ⊤) :=
    hmod.comp (tendsto_add_atTop_nat N)
  have htlim : Tendsto t atTop (𝓝 0) := by
    apply MCWDClassification.prop52_period_tendsto_zero_of_modulus (r - l) (sub_pos.mpr hlr) t
      (Eventually.of_forall ht)
    exact hmod'.congr' (Eventually.of_forall heMod)
  refine ⟨N, l, r, B', t, e, h0, ?_, hmod', htlim⟩
  intro n
  have hn := (hN (n + N) (by omega)).1
  exact ⟨ht n, hn.1, hn.2.2.2.2, hn.2.2.1, hn.2.2.2.1,
    heS n, heT n, heNorm n, heHol n, heiHol n, heMod n⟩
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData
