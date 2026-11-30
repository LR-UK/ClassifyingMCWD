module
public import MCWDClassification.ShiftedSystems
public import MCWDClassification.ContractingLimitZero

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification
namespace PreferredDiscLift
variable {F : HyperbolicSystem} {z : F.U 0}

/-- Restrict the author's preferred lift to the maps starting at time k. -/
def shift (L : PreferredDiscLift F z) (k : ℕ) :
    PreferredDiscLift (F.shift k) (F.orbit z k) where
  cover := fun n => L.cover (k + n)
  map := fun n => L.map (k + n)
  cover_zero := fun n => by
    rw [HyperbolicSystem.shift_orbit]
    exact L.cover_zero (k + n)
  holomorphic := fun n => L.holomorphic (k + n)
  nonconstant := fun n => L.nonconstant (k + n)
  map_zero := fun n => L.map_zero (k + n)
  intertwines := fun n => L.intertwines (k + n)
  derivative_eq := fun n => by
    rw [HyperbolicSystem.shift_distortion]
    exact L.derivative_eq (k + n)
  derivative_norm := fun n => by
    rw [HyperbolicSystem.shift_distortion]
    exact L.derivative_norm (k + n)
  positive_at_regular := fun n => by
    simp only [HyperbolicSystem.shift_orbit]
    exact L.positive_at_regular (k + n)

@[simp] theorem shift_liftedDiscIterate (L : PreferredDiscLift F z) (k n : ℕ) :
    liftedDiscIterate (L.shift k).map 0 n = liftedDiscIterate L.map k n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change L.map (k + (0 + n)) ∘ liftedDiscIterate (L.shift k).map 0 n =
      L.map (k + n) ∘ liftedDiscIterate L.map k n
    simp only [Nat.zero_add, ih]

/-- The contracting branch of Lemma 4.1 for every starting time, by
applying the same zero-limit proof to the shifted preferred lift. -/
theorem iterates_tendsto_zero_at_every_time_of_contracting
    (L : PreferredDiscLift F z) (hF : F.InfinitesimallyContracting) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun n => planeExtension (fun u => (liftedDiscIterate L.map k n u : ℂ)))
      0 atTop (ball (0 : ℂ) 1) := by
  simpa only [shift_liftedDiscIterate] using
    (L.shift k).iterates_tendsto_zero_of_contracting (F.shift_infinitesimallyContracting hF k)

end PreferredDiscLift
end MCWDClassification
