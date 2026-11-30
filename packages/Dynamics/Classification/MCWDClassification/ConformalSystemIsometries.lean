module
public import MCWDClassification.GeometryCompatibility
public import MCWDClassification.OrbitBehaviour

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- A biholomorphic map preserves the intrinsic hyperbolic distance, by
Schwarz–Pick in both directions. This applies to the actual surface
homeomorphism and does not assert injectivity of a general covering. -/
theorem coverDistance_holomorphic_homeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace ℂ X] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y]
    (p : DiscCover X) (q : DiscCover Y) (e : X ≃ₜ Y)
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e)
    (hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm) (x y : X) :
    coverDistance q (e x) (e y) = coverDistance p x y := by
  apply le_antisymm (coverDistance_nonexpansive p q hh x y)
  simpa only [Homeomorph.symm_apply_apply] using
    coverDistance_nonexpansive q p hi (e x) (e y)

namespace HyperbolicSystem

/-- If every sufficiently late system map is a conformal isomorphism,
one common time threshold works for all noncoalescing pairs. This is the
finite eventual-connectivity branch in the author's Bolsch proof route. -/
theorem globallyEventuallyIsometric_of_eventually_conformal_isomorphism
    (F : HyperbolicSystem)
    (h : ∀ᶠ n in atTop, ∃ e : F.U n ≃ₜ F.U (n + 1),
      (e : F.U n → F.U (n + 1)) = F.map n ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm) :
    F.GloballyEventuallyIsometric := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have hstep : ∀ n ≥ N, ∀ x y, F.orbitDistance (n + 1) x y = F.orbitDistance n x y := by
    intro n hn x y
    obtain ⟨e, he, hh, hi⟩ := hN n hn
    change coverDistance (F.discCover (n + 1)) (F.map n (F.orbit x n))
      (F.map n (F.orbit y n)) = _
    rw [← he]
    exact coverDistance_holomorphic_homeomorph (F.discCover n) (F.discCover (n + 1))
      e hh hi (F.orbit x n) (F.orbit y n)
  refine ⟨N, fun x y hne => ⟨F.orbitDistance N x y, ?_, ?_⟩⟩
  · exact coverDistance_pos_of_ne (F.discCover N) (fun he => hne ⟨N, he⟩)
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    clear hn
    induction k with
    | zero => rfl
    | succ k ih => exact (hstep (N + k) (Nat.le_add_right N k) x y).trans ih

end HyperbolicSystem
end MCWDClassification
