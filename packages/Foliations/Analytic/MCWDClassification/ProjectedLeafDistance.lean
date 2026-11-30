module
public import MCWDClassification.MinimisingLifts

@[expose] public section
open Set AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

variable {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M]

/-- The projected-set distance agrees with the distance to a chosen lift
when all competing lifts within a fixed comparison radius belong to that lift.
This is the cutoff step in the revised dynamical-foliation proof. -/
theorem projected_set_distance_eq_of_local_saturation
    (p : DiscCover M) (a : unitDisc) (S : Set unitDisc)
    (b₀ : unitDisc) (hb₀ : b₀ ∈ S)
    (hlocal : ∀ b : unitDisc, p.projection b ∈ p.projection '' S →
      RiemannDynamics.hyperbolicDistDisk (a : ℂ) b ≤
        RiemannDynamics.hyperbolicDistDisk (a : ℂ) b₀ → b ∈ S) :
    sInf ((fun y : M => coverDistance p (p.projection a) y) '' (p.projection '' S)) =
      sInf ((fun b : unitDisc => RiemannDynamics.hyperbolicDistDisk (a : ℂ) b) '' S) := by
  have hdisc : BddBelow ((fun b : unitDisc =>
      RiemannDynamics.hyperbolicDistDisk (a : ℂ) b) '' S) :=
    ⟨0, by rintro r ⟨b, hb, rfl⟩; exact RiemannDynamics.hyperbolicDistDisk_nonneg _ _⟩
  have hsurface : BddBelow ((fun y : M => coverDistance p (p.projection a) y) ''
      (p.projection '' S)) :=
    ⟨0, by rintro r ⟨y, hy, rfl⟩; exact coverDistance_nonneg _ _ _⟩
  apply le_antisymm
  · apply le_csInf ((show S.Nonempty from ⟨b₀, hb₀⟩).image _)
    rintro r ⟨b, hb, rfl⟩
    exact (csInf_le hsurface ⟨p.projection b, ⟨b, hb, rfl⟩, rfl⟩).trans
      (coverDistance_le p a b)
  · apply le_csInf (((show S.Nonempty from ⟨b₀, hb₀⟩).image _).image _)
    rintro r ⟨y, hy, rfl⟩
    obtain ⟨b, hb, heq⟩ := exists_minimising_lift p a y
    dsimp only
    rw [heq]
    by_cases hle : RiemannDynamics.hyperbolicDistDisk (a : ℂ) b ≤
        RiemannDynamics.hyperbolicDistDisk (a : ℂ) b₀
    · exact csInf_le hdisc ⟨b, hlocal b (hb.symm ▸ hy) hle, rfl⟩
    · exact (csInf_le hdisc ⟨b₀, hb₀, rfl⟩).trans (le_of_not_ge hle)

end MCWDClassification
