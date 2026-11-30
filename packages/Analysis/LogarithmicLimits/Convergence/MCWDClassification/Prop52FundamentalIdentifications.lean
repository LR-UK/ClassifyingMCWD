module
public import MCWDClassification.Prop52RealFundamentalLifts
public import MCWDClassification.Prop52SmallCoordinateCorrections
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
open Set Function Filter Topology AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification

/-- The existing moving-point compactness/Hurwitz result gives one uniform
small-disc test for any prescribed automorphism neighbourhood. Identity terms
are included. This is used only for the actual fundamental-segment collisions. -/
theorem prop52_uniform_small_point_identification
    (V : Set DiscAut) (hV : V ∈ 𝓝 (1 : DiscAut)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ e : DiscAut,
      (e ≠ 1 → ∀ a, e.val a ≠ a) → ∀ x y : unitDisc,
      ‖(x : ℂ)‖ < ε → ‖(y : ℂ)‖ < ε → e.val x = y → e ∈ V := by
  classical
  by_contra hnone
  push Not at hnone
  have hex (n : ℕ) : ∃ (e : DiscAut) (x y : unitDisc),
      (e ≠ 1 → ∀ a, e.val a ≠ a) ∧
      ‖(x : ℂ)‖ < 1 / ((n : ℝ) + 1) ∧ ‖(y : ℂ)‖ < 1 / ((n : ℝ) + 1) ∧
      e.val x = y ∧ e ∉ V := by
    obtain ⟨e, hf, x, y, hx, hy, hxy, hnot⟩ := hnone (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨e, x, y, hf, hx, hy, hxy, hnot⟩
  choose e x y hfree hxnorm hynorm hxy hnot using hex
  have hscale : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hxval : Tendsto (fun n => (x n : ℂ)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun n => norm_nonneg _) (fun n => (hxnorm n).le) hscale)
  have hyval : Tendsto (fun n => (y n : ℂ)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun n => norm_nonneg _) (fun n => (hynorm n).le) hscale)
  have hx : Tendsto x atTop (𝓝 discZero) := tendsto_subtype_rng.mpr hxval
  have hy : Tendsto y atTop (𝓝 discZero) := tendsto_subtype_rng.mpr hyval
  have hy' : Tendsto (fun n => (e n).val (x n)) atTop (𝓝 discZero) :=
    hy.congr' (Eventually.of_forall (fun n => (hxy n).symm))
  have he := prop52_discAut_tendsto_one_of_moving_points e x hx hy' hfree
  obtain ⟨n, hn⟩ := (he.eventually hV).exists
  exact hnot n hn

namespace PreferredDiscLift.Prop52FullCoordinateData

/-- Every possible actual deck identification between points on the
shrinking real fundamental segment eventually commutes with its SAME
minimizing generator. The smallness and the commutation are both derived. -/
theorem fundamental_segment_identifications_commute
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    (C : Prop52FullCoordinateData A) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc (0 : ℝ) (C.period n), ∀ r ∈ Icc (0 : ℝ) (C.period n),
      ∀ δ : discDeckGroup (P.cover (n + A.cutoff)),
        δ.val.val (C.realLift n s) = C.realLift n r → Commute δ.val (C.generator n).val := by
  obtain ⟨V, hV, hcomm⟩ := exists_fuchsian_commuting_neighborhood
  obtain ⟨ε, hε, hsmall⟩ := prop52_uniform_small_point_identification V hV
  filter_upwards [C.realLift_fundamental_small hc ε hε, C.generator_limit.eventually hV] with n hn hγn
  intro s hs r hr δ hrel
  have hδ : δ.val ∈ V := hsmall δ.val
    (fun hne a => discDeckGroup_fixed_point_free (P.cover (n + A.cutoff)) δ
      (fun heq => hne (congrArg Subtype.val heq)) a)
    (C.realLift n s) (C.realLift n r) (hn s hs) (hn r hr) hrel
  exact hcomm (discDeckClosedSubgroup (P.cover (n + A.cutoff)))
    ⟨discDeckGroup_discrete _, discDeckGroup_torsionFree _⟩
    δ.val δ.property (C.generator n).val (C.generator n).property hδ hγn

end PreferredDiscLift.Prop52FullCoordinateData
end MCWDClassification

