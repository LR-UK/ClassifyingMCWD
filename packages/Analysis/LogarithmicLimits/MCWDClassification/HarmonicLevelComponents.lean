module
public import MCWDClassification.LevelComponents
public import MCWDClassification.HarmonicSequenceUniqueness

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M]

/-- Deck transformations permute the connected components of pulled-back
levels. This is the connected-component invariance needed in Theorem 4.5;
the analytic local foliation model remains a separate obligation. -/
theorem disc_deck_image_levelComponent (p : DiscCover M) (u : M → ℝ)
    (γ : discDeckGroup p) (x : unitDisc) :
    γ.val.val '' levelComponent (u ∘ p.projection) x =
      levelComponent (u ∘ p.projection) (γ.val.val x) := by
  apply image_levelComponent_homeomorph
  intro y
  simp only [comp_apply, γ.property y]

/-- Projection sends a connected component of a lifted level into a
connected component of the surface level. -/
theorem projection_mapsTo_levelComponent (p : DiscCover M) (u : M → ℝ) (x : unitDisc) :
    MapsTo p.projection (levelComponent (u ∘ p.projection) x)
      (levelComponent u (p.projection x)) :=
  mapsTo_levelComponent (u ∘ p.projection) u p.projection p.holomorphic.continuous
    (fun _ => rfl) x

/-- Functional recursion sends connected level components forward. This
uses the system maps on the surfaces; it does not alter the held printed
clause of Theorem 4.5. -/
theorem system_mapsTo_levelComponent (F : HyperbolicSystem)
    (u : ∀ n, F.U n → ℝ) (hrec : ∀ n y, u n y = u (n + 1) (F.map n y))
    (n : ℕ) (x : F.U n) :
    MapsTo (F.map n) (levelComponent (u n) x)
      (levelComponent (u (n + 1)) (F.map n x)) :=
  mapsTo_levelComponent (u n) (u (n + 1)) (F.map n) (F.holomorphic n).continuous (hrec n) x

/-- The component form of the proved orbit-level correspondence. Pulling
back an orbit and then taking its component is identified with the lifted
harmonic level component; whole fibres are not assumed connected. -/
theorem levelComponent_eq_limit_orbit_component (p : DiscCover M)
    (H : ClosedSubgroup DiscAut) (G : unitDisc → unitDisc) (u : M → ℝ)
    (hlevels : ∀ a b : unitDisc, u (p.projection a) = u (p.projection b) ↔
      ∃ γ : H, γ.val.val (G a) = G b) (a : unitDisc) :
    levelComponent (u ∘ p.projection) a =
      connectedComponentIn (G ⁻¹' {v | ∃ γ : H, γ.val.val (G a) = v}) a := by
  unfold levelComponent
  have heq := level_preimage_eq_limit_orbit_preimage p H G u hlevels a
  exact congrArg (fun S => connectedComponentIn S a) heq

end MCWDClassification
