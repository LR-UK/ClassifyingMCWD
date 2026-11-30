module
public import MCWDClassification.PreferredLiftData
public import MCWDClassification.DiscNonconstantComposition
public import MCWDClassification.DescendedLeafInterior

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Manifold
namespace MCWDClassification

/-- Openness of a lifted map descends through the two covering maps. -/
theorem isOpenMap_of_open_cover_lift
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace ℂ M] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 M] [IsManifold 𝓘(ℂ) 1 N]
    (p : DiscCover M) (q : DiscCover N) (f : M → N) (g : unitDisc → unitDisc)
    (hg : IsOpenMap g) (hfac : f ∘ p.projection = q.projection ∘ g) :
    IsOpenMap f := by
  intro U hU
  have heq : f '' U = q.projection '' (g '' (p.projection ⁻¹' U)) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨a, rfl⟩ := p.surjective x
      exact ⟨g a, ⟨a, hx, rfl⟩, (congrFun hfac a).symm⟩
    · rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨p.projection a, ha, congrFun hfac a⟩
  rw [heq]
  exact q.covering.isOpenMap _ (hg _ (hU.preimage p.holomorphic.continuous))

namespace PreferredDiscLift

/-- Each actual system map is open, using its nonconstant holomorphic disc lift. -/
theorem system_map_isOpenMap {F : HyperbolicSystem} {z : F.U 0}
    (P : PreferredDiscLift F z) (n : ℕ) : IsOpenMap (F.map n) :=
  isOpenMap_of_open_cover_lift (P.cover n) (P.cover (n + 1)) (F.map n) (P.map n)
    (disc_nonconstant_isOpenMap (P.map n) (P.holomorphic n) (P.nonconstant n))
    (P.intertwines n)

/-- The forward-orbit maps are open at every finite time. -/
theorem orbit_isOpenMap {F : HyperbolicSystem} {z : F.U 0}
    (P : PreferredDiscLift F z) (n : ℕ) : IsOpenMap (fun x => F.orbit x n) := by
  induction n with
  | zero =>
      intro U hU
      simpa using hU
  | succ n ih => exact (P.system_map_isOpenMap n).comp ih

/-- The forward image of a set with nonempty interior cannot be contained
in a leaf with empty interior. This uses the actual iterate, not an
assumed open map. -/
theorem orbit_image_not_contained_in_leaf
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (n : ℕ) (D : SingularAnalyticFoliation (F.U n))
    (hD : ∀ x, interior (D.leaf x) = ∅)
    {K : Set (F.U 0)} (hK : (interior K).Nonempty) :
    ¬ ∃ x, (fun a => F.orbit a n) '' K ⊆ D.leaf x :=
  open_image_not_contained_in_leaf D hD (fun a => F.orbit a n) (P.orbit_isOpenMap n) hK

/-- The non-single-leaf condition for forward images with the actual
projected holomorphic-coordinate leaf formula. -/
theorem orbit_image_not_contained_in_projected_leaf
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (n : ℕ) (h : unitDisc → ℂ)
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (hn : ¬ ∃ c : ℂ, ∀ a, h a = c)
    (u : F.U n → ℝ) (hu : ∀ a, u ((P.cover n).projection a) = (h a).im)
    (D : SingularAnalyticFoliation (F.U n))
    (hD : ∀ a, D.leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (h b).im) a)
    {K : Set (F.U 0)} (hK : (interior K).Nonempty) :
    ¬ ∃ x, (fun a => F.orbit a n) '' K ⊆ D.leaf x :=
  P.orbit_image_not_contained_in_leaf n D
    (projected_coordinate_leaf_interior_empty (P.cover n) h hh hn u hu D hD) hK
end PreferredDiscLift
end MCWDClassification

