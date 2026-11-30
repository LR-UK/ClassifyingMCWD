module
public import MCWDClassification.CountableCoincidenceClasses
public import MCWDClassification.OrbitDistanceEquicontinuity
public import Mathlib.Topology.Algebra.Module.Cardinality

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- A nonempty open subset of a complex surface is uncountable. Reuses
Mathlib's dense complement of a countable subset in a complex chart. -/
theorem not_countable_open_surface {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] {S : Set X} (hS : IsOpen S) (hne : S.Nonempty) :
    ¬ S.Countable := by
  intro hc
  obtain ⟨x, hx⟩ := hne
  let e := chartAt ℂ x
  have ho : IsOpen (e '' (e.source ∩ S)) := e.isOpen_image_source_inter hS
  have hn : (e '' (e.source ∩ S)).Nonempty :=
    ⟨e x, x, ⟨mem_chart_source ℂ x, hx⟩, rfl⟩
  have hcount := (hc.mono (inter_subset_right : e.source ∩ S ⊆ S)).image e
  obtain ⟨a, hac, ha⟩ := (hcount.dense_compl ℂ).inter_open_nonempty _ ho hn
  exact ha hac

namespace HyperbolicSystem

/-- Surjectivity of all source coverings gives surjectivity at every time. -/
theorem orbit_surjective_of_surjective_maps (F : HyperbolicSystem)
    (hs : ∀ n, Surjective (F.map n)) (n : ℕ) : Surjective (fun x => F.orbit x n) := by
  induction n with
  | zero => exact surjective_id
  | succ n ih => exact (hs n).comp ih

/-- The non-global claim in the Theorem1.6 source proof, with its
noncoalescing-pair exclusion made explicit. At any proposed common time,
a new collision gives a strict distance drop on an open set. The checked
countability of exceptional classes supplies a noncoalescing witness. -/
theorem not_globallyEventuallyIsometric_of_noninjective_coverings
    (F : HyperbolicSystem) (hs : ∀ n, Surjective (F.map n))
    (hi : ∀ n, ¬ Injective (F.map n)) : ¬ F.GloballyEventuallyIsometric := by
  rintro ⟨N, hN⟩
  obtain ⟨a, b, hab, hne⟩ := not_injective_iff.mp (hi N)
  obtain ⟨x, hx⟩ := F.orbit_surjective_of_surjective_maps hs N a
  obtain ⟨y, hy⟩ := F.orbit_surjective_of_surjective_maps hs N b
  change F.orbit x N = a at hx
  change F.orbit y N = b at hy
  have hp : 0 < F.orbitDistance N x y :=
    coverDistance_pos_of_ne (F.discCover N) (by rw [hx, hy]; exact hne)
  have hz : F.orbitDistance (N + 1) x y = 0 := by
    change coverDistance (F.discCover (N + 1)) (F.map N (F.orbit x N))
      (F.map N (F.orbit y N)) = 0
    rw [hx, hy, hab]
    exact coverDistance_self _ _
  let S := {w : F.U 0 | F.orbitDistance (N + 1) w x < F.orbitDistance N w x}
  have hS : IsOpen S := isOpen_lt
    ((F.equicontinuous_orbitDistance x).continuous (N + 1))
    ((F.equicontinuous_orbitDistance x).continuous N)
  have hyS : y ∈ S := by
    change F.orbitDistance (N + 1) y x < F.orbitDistance N y x
    unfold orbitDistance at *
    rw [coverDistance_comm _ (F.orbit y (N + 1)),
      coverDistance_comm _ (F.orbit y N), hz]
    exact hp
  obtain ⟨w, hw, hnc⟩ := F.exists_noncoincident_mem_of_uncountable x S
    (not_countable_open_surface hS ⟨y, hyS⟩)
  obtain ⟨c, _, hc⟩ := hN x w hnc
  change F.orbitDistance (N + 1) w x < F.orbitDistance N w x at hw
  unfold orbitDistance at hw
  rw [coverDistance_comm _ (F.orbit w (N + 1)),
    coverDistance_comm _ (F.orbit w N)] at hw
  change F.orbitDistance (N + 1) x w < F.orbitDistance N x w at hw
  rw [hc (N + 1) (Nat.le_succ _), hc N le_rfl] at hw
  exact (lt_irrefl c) hw

end HyperbolicSystem
end MCWDClassification
