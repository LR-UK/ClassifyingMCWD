module
public import MCWDClassification.DeckGeometry
public import MCWDClassification.DiscProperness

@[expose] public section
open Set Function Metric
open scoped Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- The hyperbolic-distance function is continuous on the disc subtype. -/
theorem disc_distance_continuous (a : unitDisc) :
    Continuous (fun b : unitDisc => RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ)) :=
  (disc_distance_continuousOn a a.property).comp_continuous continuous_subtype_val
    (fun b => b.property)

/-- Closed hyperbolic balls are compact in the disc subtype topology. -/
theorem disc_sublevel_isCompact (a : unitDisc) (R : ℝ) :
    IsCompact {b : unitDisc | RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ) ≤ R} := by
  rw [Subtype.isCompact_iff]
  have he : (Subtype.val : unitDisc → ℂ) ''
      {b : unitDisc | RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ) ≤ R} =
      {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧ RiemannDynamics.hyperbolicDistDisk (a : ℂ) z ≤ R} := by
    ext z
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b.property, hb⟩
    · rintro ⟨hz, hd⟩
      exact ⟨⟨z, hz⟩, hd, rfl⟩
  rw [he]
  exact disc_distance_sublevel_isCompact a a.property R

variable {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M]

/-- A closest lift of the second point exists with the first lift fixed.
This is the attained-distance fact used in Proposition 3.4. -/
theorem exists_minimising_lift (p : DiscCover M) (a : unitDisc) (y : M) :
    ∃ b : unitDisc, p.projection b = y ∧
      coverDistance p (p.projection a) y =
        RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ) := by
  obtain ⟨b₀, hb₀⟩ := p.surjective y
  let R := RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b₀ : ℂ)
  let K : Set unitDisc := {b | p.projection b = y ∧
    RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ) ≤ R}
  have hKclosed : IsClosed K :=
    (isClosed_singleton.preimage p.holomorphic.continuous).inter
      (isClosed_le (disc_distance_continuous a) continuous_const)
  have hK : IsCompact K := (disc_sublevel_isCompact a R).of_isClosed_subset hKclosed
    (fun b hb => hb.2)
  have hne : K.Nonempty := ⟨b₀, hb₀, le_rfl⟩
  obtain ⟨b, hb, hmin⟩ := hK.exists_isMinOn hne (disc_distance_continuous a).continuousOn
  have hall (c : unitDisc) (hc : p.projection c = y) :
      RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ) ≤
        RiemannDynamics.hyperbolicDistDisk (a : ℂ) (c : ℂ) := by
    by_cases hcle : RiemannDynamics.hyperbolicDistDisk (a : ℂ) (c : ℂ) ≤ R
    · exact hmin ⟨hc, hcle⟩
    · exact hb.2.trans (le_of_not_ge hcle)
  refine ⟨b, hb.1, le_antisymm ?_ ?_⟩
  · simpa only [hb.1] using coverDistance_le p a b
  · rw [coverDistance_eq_fixed_lift_inf]
    apply le_csInf (s := {r : ℝ | ∃ c : unitDisc, p.projection c = y ∧
      r = RiemannDynamics.hyperbolicDistDisk (a : ℂ) (c : ℂ)}) ⟨_, b₀, hb₀, rfl⟩
    rintro r ⟨c, hc, rfl⟩
    exact hall c hc

end MCWDClassification

