module
public import MCWDClassification.GenusZeroHarmonicEndSeparators
public import MCWDClassification.SeparatingLeavesEndLimits
public import MCWDClassification.ProperHarmonicLeafCompactness

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology Manifold
namespace MCWDClassification.PreferredDiscLift

/-- The actual genus-zero separating leaves transport to any contraction
coordinate at every starting time, by equality of its connected level sets. -/
theorem genusZero_separating_coordinate_leaves_at_every_time
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin)
    (hp : ∀ n, IsProperMap (F.map n))
    (u : ∀ n, F.U n → ℝ)
    (hu : ∀ k x y, u k x = u k y ↔
      Tendsto (fun j => (F.shift k).orbitDistance j x y) atTop (𝓝 0))
    (k : ℕ) (hgenus : SurfaceGenusZero (F.U k))
    (K : Set (F.U k)) (hK : IsCompact K) (hcK : IsConnected K)
    (e : SurfaceEnd (F.U k)) :
    ∃ x, ∃ hc : IsCompact (levelComponent (u k) x),
      Disjoint K (e.region (levelComponent (u k) x) hc) := by
  obtain ⟨v, _, _, hv, hs⟩ :=
    (P.shift k).exists_coordinates_with_genusZero_end_separating_leaves
      (F.shift_not_infinitesimallyContracting hF k)
      (F.shift_essentiallyThin_of_noncontracting hF hthin k)
      (fun n => hp (k + n)) hgenus
  obtain ⟨x, hj, _, hd⟩ := hs K hK hcK e
  have hlevels : ∀ y, v 0 y = v 0 x ↔ u k y = u k x := by
    intro y
    rw [hv 0 y x, hu k y x]
    simp only [HyperbolicSystem.shift_zero_orbitDistance]
  have heq : levelComponent (v 0) x = levelComponent (u k) x := by
    unfold levelComponent
    congr 1
    ext y
    exact hlevels y
  have hc : IsCompact (levelComponent (u k) x) := heq ▸ hj.isCompact
  refine ⟨x, hc, ?_⟩
  convert hd using 1
  congr 1
  congr 1
  exact heq.symm

/-- The two intrinsic end-boundary disjointness assertions of Proposition5.3,
using only genus zero and the established contraction-coordinate criterion. -/
theorem genusZero_coordinate_end_boundaries_disjoint_at_every_time
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin)
    (hp : ∀ n, IsProperMap (F.map n))
    (u : ∀ n, F.U n → ℝ)
    (hu : ∀ k x y, u k x = u k y ↔
      Tendsto (fun j => (F.shift k).orbitDistance j x y) atTop (𝓝 0))
    (k : ℕ) (hgenus : SurfaceGenusZero (F.U k)) :
    Disjoint {e : SurfaceEnd (F.U k) | e.HasCurveLimit (u k) (𝓝 0)}
      {e | e.HasCurveLimit (u k) (𝓝 1)} ∧
    Disjoint {e : SurfaceEnd (F.U k) | e.HasCurveLimit (u k) (𝓝 0)}
      {e | e.HasCurveLimit (u k) atTop} := by
  have hs := fun e K hK hcK =>
    P.genusZero_separating_coordinate_leaves_at_every_time
      hF hthin hp u hu k hgenus K hK hcK e
  constructor
  · apply disjoint_left.mpr
    intro e ha hb
    exact SurfaceEnd.not_two_finite_limits_of_leaf_separators
      (P.cover k) (u k) e (hs e) zero_lt_one ha hb
  · apply disjoint_left.mpr
    intro e ha hb
    exact SurfaceEnd.not_finite_and_infinite_limits_of_leaf_separators
      (P.cover k) (u k) e (hs e) ha hb

end MCWDClassification.PreferredDiscLift


