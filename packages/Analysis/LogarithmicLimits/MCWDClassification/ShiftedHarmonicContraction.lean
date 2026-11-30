module
public import MCWDClassification.HarmonicLevelContraction
public import MCWDClassification.ShiftedPreferredLift

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The harmonic level/contraction equivalence at every starting time,
obtained from the same geometric deck-group limit by passing to its tails. -/
theorem PreferredDiscLift.level_eq_iff_shifted_orbitDistance_tendsto_zero
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ k, TendstoLocallyUniformly (fun n => liftedDiscIterate L.map k n) (G k) atTop)
    (H : ClosedSubgroup DiscAut)
    (hgroups : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (L.cover n) : Set DiscAut)) H)
    (u : ∀ k, F.U k → ℝ)
    (hlevels : ∀ k a b, u k ((L.cover k).projection a) = u k ((L.cover k).projection b) ↔
      ∃ γ : H, γ.val.val (G k a) = G k b) (k : ℕ) (x y : F.U k) :
    u k x = u k y ↔
      Tendsto (fun n => (F.shift k).orbitDistance n x y) atTop (𝓝 0) := by
  have htail : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup ((L.shift k).cover n) : Set DiscAut)) H :=
    hgroups.subsequence (show StrictMono (fun n : ℕ => k + n) from
      fun _ _ h => Nat.add_lt_add_left h k)
  have ht : TendstoLocallyUniformly
      (fun n => liftedDiscIterate (L.shift k).map 0 n) (G k) atTop := by
    simpa only [L.shift_liftedDiscIterate] using hG k
  exact (L.shift k).level_eq_iff_orbitDistance_tendsto_zero
    (G k) ht H htail (u k) (by simpa only [PreferredDiscLift.shift, Nat.add_zero] using hlevels k) x y

/-- Every leaf of the analytic level foliation contracts under the system
starting at its own time. The leaves are connected components, not entire levels. -/
theorem PreferredDiscLift.level_foliations_contract_at_every_time
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ k, TendstoLocallyUniformly (fun n => liftedDiscIterate L.map k n) (G k) atTop)
    (H : ClosedSubgroup DiscAut)
    (hgroups : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (L.cover n) : Set DiscAut)) H)
    (u : ∀ k, F.U k → ℝ)
    (hlevels : ∀ k a b, u k ((L.cover k).projection a) = u k ((L.cover k).projection b) ↔
      ∃ γ : H, γ.val.val (G k a) = G k b)
    (C : ∀ k, SingularAnalyticFoliation (F.U k))
    (hC : ∀ k a, (C k).leaf a = levelComponent (u k) a) :
    ∀ k a x y, x ∈ (C k).leaf a → y ∈ (C k).leaf a →
      Tendsto (fun n => (F.shift k).orbitDistance n x y) atTop (𝓝 0) := by
  intro k
  exact foliation_contracts_of_level_components (F.shift k) (u k) (C k) (hC k)
    (fun x y h => (L.level_eq_iff_shifted_orbitDistance_tendsto_zero
      G hG H hgroups u hlevels k x y).mp h)

end MCWDClassification
