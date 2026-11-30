module
public import MCWDClassification.GenusZeroAllTimeEndBoundaries
public import MCWDClassification.EndCurveLimits

@[expose] public section
open Set Filter
open scoped Topology Manifold
namespace MCWDClassification

/-- Proper end maps transfer disjointness of the two curve-limit end sets
from a later time to an earlier time. This is the later-time formulation of the current revised manuscript. -/
theorem end_boundaries_disjoint_of_later_disjoint
    (F : HyperbolicSystem) (hp : ∀ n, IsProperMap (F.map n))
    (u : ∀ n, F.U n → ℝ)
    (hrec : ∀ n x, u n x = u (n + 1) (F.map n x))
    (l₁ l₂ : Filter ℝ) (n m : ℕ) (hnm : n ≤ m)
    (hdis : Disjoint {e : SurfaceEnd (F.U m) | e.HasCurveLimit (u m) l₁}
      {e | e.HasCurveLimit (u m) l₂}) :
    Disjoint {e : SurfaceEnd (F.U n) | e.HasCurveLimit (u n) l₁}
      {e | e.HasCurveLimit (u n) l₂} := by
  have step (k : ℕ)
      (hd : Disjoint {e : SurfaceEnd (F.U (k + 1)) | e.HasCurveLimit (u (k + 1)) l₁}
        {e | e.HasCurveLimit (u (k + 1)) l₂}) :
      Disjoint {e : SurfaceEnd (F.U k) | e.HasCurveLimit (u k) l₁}
        {e | e.HasCurveLimit (u k) l₂} := by
    apply disjoint_left.mpr
    intro e ha hb
    exact disjoint_left.mp hd (ha.map (F.map k) (hp k) (hrec k))
      (hb.map (F.map k) (hp k) (hrec k))
  have transfer : ∀ j k : ℕ,
      Disjoint {e : SurfaceEnd (F.U (k + j)) | e.HasCurveLimit (u (k + j)) l₁}
        {e | e.HasCurveLimit (u (k + j)) l₂} →
      Disjoint {e : SurfaceEnd (F.U k) | e.HasCurveLimit (u k) l₁}
        {e | e.HasCurveLimit (u k) l₂} := by
    intro j
    induction j with
    | zero =>
        intro k hd
        simpa only [Nat.add_zero] using hd
    | succ j ih =>
        intro k hd
        apply ih k
        apply step (k + j)
        simpa only [Nat.add_succ] using hd
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnm
  exact transfer j n hdis

/-- Separation at time n needs genus zero only at some time m ≥ n.
The other system and properness assumptions are unchanged. -/
theorem PreferredDiscLift.end_boundaries_disjoint_of_later_genusZero
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin)
    (hp : ∀ n, IsProperMap (F.map n)) (u : ∀ n, F.U n → ℝ)
    (hu : ∀ k x y, u k x = u k y ↔
      Tendsto (fun j => (F.shift k).orbitDistance j x y) atTop (𝓝 0))
    (hrec : ∀ n x, u n x = u (n + 1) (F.map n x))
    (n : ℕ) (hgenus : ∃ m, n ≤ m ∧ SurfaceGenusZero (F.U m)) :
    Disjoint {e : SurfaceEnd (F.U n) | e.HasCurveLimit (u n) (𝓝 0)}
      {e | e.HasCurveLimit (u n) (𝓝 1)} ∧
    Disjoint {e : SurfaceEnd (F.U n) | e.HasCurveLimit (u n) (𝓝 0)}
      {e | e.HasCurveLimit (u n) atTop} := by
  obtain ⟨m, hnm, hm⟩ := hgenus
  have hd := P.genusZero_coordinate_end_boundaries_disjoint_at_every_time
    hF hthin hp u hu m hm
  exact ⟨end_boundaries_disjoint_of_later_disjoint F hp u hrec _ _ n m hnm hd.1,
    end_boundaries_disjoint_of_later_disjoint F hp u hrec _ _ n m hnm hd.2⟩

#print axioms end_boundaries_disjoint_of_later_disjoint
#print axioms PreferredDiscLift.end_boundaries_disjoint_of_later_genusZero
end MCWDClassification
