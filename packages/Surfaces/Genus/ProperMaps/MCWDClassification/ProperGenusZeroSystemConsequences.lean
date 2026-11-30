module
public import MCWDClassification.ProperSurfaceGenusZeroPreservation
public import MCWDClassification.LateGenusZeroEndBoundaries
public import MCWDClassification.SystemOpenMaps
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Function Topology
open scoped Topology Manifold
namespace MCWDClassification.PreferredDiscLift

/-- Genus zero at one time persists under all the subsequent proper
holomorphic maps of the actual system. -/
theorem genusZero_forward_of_proper
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hp : ∀ n, IsProperMap (F.map n)) (n₀ : ℕ)
    (hgenus : SurfaceGenusZero (F.U n₀)) :
    ∀ n ≥ n₀, SurfaceGenusZero (F.U n) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hgenus
  | succ k _ ih =>
      exact surfaceGenusZero_target_of_proper_open_holomorphic
        (F.map k) (F.holomorphic k) (P.system_map_isOpenMap k) (hp k) ih

/-- The revised Proposition 5.3 requires genus zero at only one time:
it persists forwards and disjointness also propagates backwards. -/
theorem end_boundaries_disjoint_of_genusZero_at_one_time
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin)
    (hp : ∀ n, IsProperMap (F.map n)) (u : ∀ n, F.U n → ℝ)
    (hu : ∀ k x y, u k x = u k y ↔
      Tendsto (fun j => (F.shift k).orbitDistance j x y) atTop (𝓝 0))
    (hrec : ∀ n x, u n x = u (n + 1) (F.map n x))
    (n₀ : ℕ) (hgenus : SurfaceGenusZero (F.U n₀)) :
    (∀ n ≥ n₀, SurfaceGenusZero (F.U n)) ∧
    ∀ n, Disjoint {e : SurfaceEnd (F.U n) | e.HasCurveLimit (u n) (𝓝 0)}
        {e | e.HasCurveLimit (u n) (𝓝 1)} ∧
      Disjoint {e : SurfaceEnd (F.U n) | e.HasCurveLimit (u n) (𝓝 0)}
        {e | e.HasCurveLimit (u n) atTop} := by
  have hforward := P.genusZero_forward_of_proper hp n₀ hgenus
  refine ⟨hforward, ?_⟩
  intro n
  exact P.end_boundaries_disjoint_of_later_genusZero hF hthin hp u hu hrec n
    ⟨max n n₀, le_max_left _ _, hforward _ (le_max_right _ _)⟩

end MCWDClassification.PreferredDiscLift
#print axioms MCWDClassification.PreferredDiscLift.genusZero_forward_of_proper
#print axioms MCWDClassification.PreferredDiscLift.end_boundaries_disjoint_of_genusZero_at_one_time
