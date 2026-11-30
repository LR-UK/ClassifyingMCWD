module
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Set.Card

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification

/-- The number of sheets of a covering is locally constant, including
empty and infinite fibres. Reuses Mathlib's evenly covered neighbourhood
and its fibre homeomorphism, without assuming the covering is normal. -/
theorem covering_fibre_card_isLocallyConstant
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsCoveringMap f) :
    IsLocallyConstant (fun y => ENat.card (f ⁻¹' {y})) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro x
  obtain ⟨hdisc, U, hxU, hU, hpU, H, hH⟩ := hf x
  refine ⟨U, hU, hxU, fun y hy => ?_⟩
  have hycov : IsEvenlyCovered f y (f ⁻¹' {x}) :=
    ⟨hdisc, U, hy, hU, hpU, H, hH⟩
  exact ENat.card_congr hycov.fiberHomeomorph.toEquiv.symm

/-- On a connected target all covering fibres have the same extended
cardinality. There is no regular/normal-cover assumption. -/
theorem covering_fibre_card_eq
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [PreconnectedSpace Y]
    {f : X → Y} (hf : IsCoveringMap f) (y z : Y) :
    ENat.card (f ⁻¹' {y}) = ENat.card (f ⁻¹' {z}) :=
  (covering_fibre_card_isLocallyConstant hf).apply_eq_of_preconnectedSpace y z

/-- A covering with nonempty source and connected target is onto. This is
proved from its fibre cardinality, since Mathlib permits empty fibres in
its definition of a covering. -/
theorem covering_surjective_of_connected_target
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty X] [PreconnectedSpace Y] {f : X → Y} (hf : IsCoveringMap f) :
    Surjective f := by
  let x : X := Classical.choice inferInstance
  intro y
  have hpos : 0 < ENat.card (f ⁻¹' {f x}) :=
    (ENat.card_pos_iff_nonempty _).mpr ⟨⟨x, rfl⟩⟩
  rw [covering_fibre_card_eq hf (f x) y] at hpos
  obtain ⟨a⟩ := (ENat.card_pos_iff_nonempty _).mp hpos
  exact ⟨a, a.property⟩

/-- Finite fibres give one positive degree on a connected target. -/
theorem exists_finite_covering_degree
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty X] [PreconnectedSpace Y] {f : X → Y} (hf : IsCoveringMap f)
    (hfin : ∀ y, (f ⁻¹' {y}).Finite) :
    ∃ d : ℕ, 0 < d ∧ ∀ y, ENat.card (f ⁻¹' {y}) = (d : ℕ∞) := by
  let x : X := Classical.choice inferInstance
  let d : ℕ := (f ⁻¹' {f x}).ncard
  have hdpos : 0 < d := (Set.ncard_pos (hfin (f x))).mpr ⟨x, rfl⟩
  refine ⟨d, hdpos, fun y => ?_⟩
  exact (covering_fibre_card_eq hf y (f x)).trans (hfin (f x)).cast_ncard_eq.symm

end MCWDClassification
