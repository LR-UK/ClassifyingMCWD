module
public import MCWDClassification.PreferredLimitStrictDistortion
public import MCWDClassification.DiscPreferredLimitSequence
public import Mathlib.Order.Interval.Finset.Basic

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift
variable {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)

/-- The full locally uniform limit sequence is unique. -/
theorem disc_limit_sequence_unique (G H : ℕ → unitDisc → unitDisc)
    (hG : ∀ k, TendstoLocallyUniformly (fun n => liftedDiscIterate L.map k n) (G k) atTop)
    (hH : ∀ k, TendstoLocallyUniformly (fun n => liftedDiscIterate L.map k n) (H k) atTop) :
    G = H := by
  funext k x
  exact tendsto_nhds_unique
    ((tendstoLocallyUniformlyOn_univ.mpr (hG k)).tendsto_at (mem_univ x))
    ((tendstoLocallyUniformlyOn_univ.mpr (hH k)).tendsto_at (mem_univ x))

/-- Infinitely many strict distortion factors exclude identity limits
at every starting time, as at manuscript lines 693--698. -/
theorem limit_ne_id_of_infinitely_many_strict_distortions
    (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ k, TendstoLocallyUniformly (fun n => liftedDiscIterate L.map k n) (G k) atTop)
    (hi : Set.Infinite {n | F.distortion n z < 1}) : ∀ k, G k ≠ id := by
  intro k
  obtain ⟨n, hn, hkn⟩ := hi.exists_gt k
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_of_lt hkn)
  apply L.limit_ne_id_of_later_map_ne_id k j (G k) (hG k)
  intro he
  have h := (L.map_eq_id_iff_distortion_eq_one (k + j)).mp he
  exact (ne_of_lt hn) h

/-- Forward semicontracting clause of Lemma 4.1: the limits approach
identity but none is identity. -/
theorem limits_of_infinitesimallySemiContracting
    (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ k, TendstoLocallyUniformly (fun n => liftedDiscIterate L.map k n) (G k) atTop)
    (hF : F.InfinitesimallySemiContracting) :
    TendstoLocallyUniformly G id atTop ∧ ∀ k, G k ≠ id := by
  obtain ⟨H, hH, ht⟩ := L.exists_disc_limit_sequence_of_summable (hF z).1
  have he := L.disc_limit_sequence_unique G H hG (fun k => (hH k).2.2.1)
  refine ⟨?_, L.limit_ne_id_of_infinitely_many_strict_distortions G hG (hF z).2⟩
  rw [he]
  exact ht

end MCWDClassification.PreferredDiscLift
