module
public import TauCeti.Topology.Continuum
public import MCWDClassification.RegularComplementConnectivity

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology
namespace MCWDClassification

/-- Actual connected components commute with a decreasing intersection
of compact sets at a point belonging to every set. Reuses TauCeti's
compact-continuum intersection theorem. -/
theorem connectedComponentIn_iInter_antitone_compact
    {X : Type*} [TopologicalSpace X] [T2Space X]
    (C : ℕ → Set X) (hmono : Antitone C) (hcompact : ∀ n, IsCompact (C n))
    {x : X} (hx : ∀ n, x ∈ C n) :
    connectedComponentIn (⋂ n, C n) x = ⋂ n, connectedComponentIn (C n) x := by
  have hcmpact (n : ℕ) : IsCompact (connectedComponentIn (C n) x) := by
    let : CompactSpace ↥(C n) := isCompact_iff_compactSpace.mp (hcompact n)
    rw [connectedComponentIn_eq_image (hx n)]
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  have hcmpmono : Antitone (fun n => connectedComponentIn (C n) x) :=
    fun _ _ h => connectedComponentIn_mono x (hmono h)
  apply Subset.antisymm
  · exact subset_iInter (fun n => connectedComponentIn_mono x (iInter_subset C n))
  · apply (TauCeti.isPreconnected_iInter_of_directed
      (fun n m => ⟨max n m, hcmpmono (Nat.le_max_left _ _), hcmpmono (Nat.le_max_right _ _)⟩)
      hcmpact (fun _ => isPreconnected_connectedComponentIn)).subset_connectedComponentIn
      (mem_iInter.mpr (fun n => mem_connectedComponentIn (hx n)))
    exact iInter_mono (fun n => connectedComponentIn_subset (C n) x)

/-- Two limiting complement points in different components are already
separated at some finite compact stage, and remain separated thereafter. -/
theorem eventually_not_mem_componentIn_of_compact_intersection
    {X : Type*} [TopologicalSpace X] [T2Space X]
    (C : ℕ → Set X) (hmono : Antitone C) (hcompact : ∀ n, IsCompact (C n))
    {x y : X} (hx : ∀ n, x ∈ C n)
    (hsep : y ∉ connectedComponentIn (⋂ n, C n) x) :
    ∃ N, ∀ n ≥ N, y ∉ connectedComponentIn (C n) x := by
  classical
  rw [connectedComponentIn_iInter_antitone_compact C hmono hcompact hx] at hsep
  have hn : ∃ N, y ∉ connectedComponentIn (C N) x := by
    simpa only [mem_iInter, not_forall] using hsep
  obtain ⟨N, hN⟩ := hn
  exact ⟨N, fun n hn hy => hN (connectedComponentIn_mono x (hmono hn) hy)⟩

/-- Finitely many distinct limiting components are simultaneously
separated at every sufficiently late compact stage. This supplies the
finite-witness part of connectivity cofinality, before any cardinal
conversion or geometric exhaustion is chosen. -/
theorem finite_component_witnesses_eventually_separated
    {X ι : Type*} [TopologicalSpace X] [T2Space X] [Finite ι]
    (C : ℕ → Set X) (hmono : Antitone C) (hcompact : ∀ n, IsCompact (C n))
    (p : ι → X) (hp : ∀ i n, p i ∈ C n)
    (hsep : ∀ i j, i ≠ j → p i ∉ connectedComponentIn (⋂ n, C n) (p j)) :
    ∃ N, ∀ n ≥ N, ∀ i j, i ≠ j → p i ∉ connectedComponentIn (C n) (p j) := by
  classical
  have hevent : ∀ i j, ∀ᶠ n : ℕ in atTop,
      i ≠ j → p i ∉ connectedComponentIn (C n) (p j) := by
    intro i j
    by_cases hij : i = j
    · exact Eventually.of_forall (fun _ hn => False.elim (hn hij))
    · obtain ⟨N, hN⟩ := eventually_not_mem_componentIn_of_compact_intersection
        C hmono hcompact (hp j) (hsep i j hij)
      exact (eventually_ge_atTop N).mono (fun n hn _ => hN n hn)
  exact eventually_atTop.mp (eventually_all.mpr (fun i => eventually_all.mpr (hevent i)))

end MCWDClassification
