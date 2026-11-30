module
public import MCWDClassification.ProperHarmonicConstruction
public import MCWDClassification.ShiftedThinNoncontracting

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- A zero-time shift preserves the actual orbit distances, despite the
independently chosen universal covers in the system definitions. -/
theorem HyperbolicSystem.shift_zero_orbitDistance (F : HyperbolicSystem)
    (n : ℕ) (x y : F.U 0) :
    (F.shift 0).orbitDistance n x y = F.orbitDistance n x y := by
  have h : (F.shift 0).orbitDistance n (F.orbit x 0) (F.orbit y 0) =
      F.orbitDistance (0 + n) x y := by
    unfold HyperbolicSystem.orbitDistance
    rw [HyperbolicSystem.shift_orbit, HyperbolicSystem.shift_orbit]
    exact coverDistance_independent _ _ _ _
  simpa only [HyperbolicSystem.orbit_zero, Nat.zero_add] using h

set_option backward.isDefEq.respectTransparency false in
/-- The harmonic contraction criterion identifies the leaves with those of
the compact-leaf construction at each new starting time. Thus every connected
level leaf is compact, not only those on the initial surface. -/
theorem isCompact_harmonic_levelComponent_at_every_time
    (F : HyperbolicSystem) (hF : ¬ F.InfinitesimallyContracting)
    (hthin : F.EssentiallyThin) (hp : ∀ n, IsProperMap (F.map n))
    (u : ∀ n, F.U n → ℝ)
    (hu : ∀ k x y, u k x = u k y ↔
      Tendsto (fun n => (F.shift k).orbitDistance n x y) atTop (𝓝 0))
    (k : ℕ) (a : F.U k) : IsCompact (levelComponent (u k) a) := by
  obtain ⟨v, _, hv, _, hc⟩ := exists_proper_harmonic_sequence_with_compact_initial_leaves
    (F.shift k) (F.shift_not_infinitesimallyContracting hF k)
    (F.shift_essentiallyThin_of_noncontracting hF hthin k) (fun n => hp (k + n))
  have he : ∀ x y : F.U k, v 0 x = v 0 y ↔ u k x = u k y := by
    intro x y
    have h := hv 0 x y
    have hd : (fun n => ((F.shift k).shift 0).orbitDistance n x y) =
        (fun n => (F.shift k).orbitDistance n x y) :=
      funext (fun n => (F.shift k).shift_zero_orbitDistance n x y)
    rw [hd] at h
    exact h.trans (hu k x y).symm
  have heq := levelComponent_eq_of_same_levels (fun x : F.U k => v 0 x) (u k) he a
  exact heq ▸ hc a

end MCWDClassification
