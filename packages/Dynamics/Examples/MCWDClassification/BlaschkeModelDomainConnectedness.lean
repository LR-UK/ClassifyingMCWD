module
public import MCWDClassification.BlaschkeModelDomainCoverings
public import MCWDClassification.PersistentDiscHoleConnectedness

@[expose] public section
open Set Metric Filter Function
open scoped Topology
namespace MCWDClassification.ModelInfiniteHoleData

/-- The actual domains constructed in Proposition 7.1 are connected.
All persistent deleted components are retained; the domains are not replaced
by their components containing zero. -/
theorem isConnected_domain (D : ModelInfiniteHoleData) (n : ℕ) :
    IsConnected (D.domain n) := by
  refine ⟨⟨0, D.zero_mem_domain n⟩, ?_⟩
  have htail : (⋃ j, (D.holes n (n + j)).support) =
      stageDeletedUnion (fun k m => (D.holes k m).support) n := by
    ext z
    constructor
    · intro hz
      obtain ⟨j, hj⟩ := mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨n + j, mem_iUnion.mpr ⟨by omega, hj⟩⟩
    · intro hz
      obtain ⟨m, hm⟩ := mem_iUnion.mp hz
      obtain ⟨hnm, hzm⟩ := mem_iUnion.mp hm
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnm
      exact mem_iUnion.mpr ⟨j, hzm⟩
  have ht : Tendsto (fun j => D.radius (n + j)) atTop (𝓝 1) := by
    simpa only [comp_def, Nat.add_comm] using D.radius_limit.comp (tendsto_add_atTop_nat n)
  change IsPreconnected (ball (0 : ℂ) 1 \ stageDeletedUnion
    (fun k m => (D.holes k m).support) n)
  rw [← htail]
  apply isPreconnected_persistent_disc_hole_complement
    (fun j => D.holes n (n + j)) (fun j => D.radius (n + j))
    (fun i j hij => D.holes_mono n (n + i) (n + j) (by omega) (by omega))
    (fun i j hij => D.radius_strict.monotone (by omega))
    (fun j => (D.radius_mem (n + j)).2) ht
  intro j
  simpa only [Nat.add_assoc] using D.new_holes_outside n (n + j) (by omega)

end MCWDClassification.ModelInfiniteHoleData
