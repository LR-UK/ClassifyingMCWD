module
public import MCWDClassification.ProjectedArcJoinSlice
public import Mathlib.Topology.Connected.Clopen

@[expose] public section
open Set Function Filter
open scoped Topology
namespace MCWDClassification

/--Source: source/MCWD.pdf.                       
                                                                     
                                                              -/
theorem closed_connected_locally_full_level_eq_component
    {X Y : Type*} [TopologicalSpace X]
    (u : X → Y) (A : Set X) (x : X) (hx : x ∈ A)
    (hclosed : IsClosed A) (hconn : IsPreconnected A)
    (hlevel : ∀ y ∈ A, u y = u x)
    (hlocal : ∀ y ∈ A, ∃ V : Set X, IsOpen V ∧ y ∈ V ∧
      {z | u z = u y} ∩ V ⊆ A) :
    A = levelComponent u x := by
  have hsub : A ⊆ levelComponent u x :=
    hconn.subset_connectedComponentIn hx hlevel
  let L := levelComponent u x
  let B : Set L := Subtype.val ⁻¹' A
  let : PreconnectedSpace L :=
    isPreconnected_iff_preconnectedSpace.mp (isConnected_levelComponent u x).isPreconnected
  have hBc : IsClosed B := hclosed.preimage continuous_subtype_val
  have hBo : IsOpen B := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    obtain ⟨V, hVo, hyV, hVA⟩ := hlocal y.val hy
    apply Filter.mem_of_superset
      ((hVo.preimage continuous_subtype_val).mem_nhds hyV)
    intro z hz
    apply hVA
    refine ⟨?_, hz⟩
    exact (levelComponent_subset u x z.property).trans (hlevel y.val hy).symm
  have hBu : B = univ := (show IsClopen B from ⟨hBc, hBo⟩).eq_univ
    ⟨⟨x, mem_levelComponent u x⟩, hx⟩
  apply Subset.antisymm hsub
  intro y hy
  have hb : (⟨y, hy⟩ : L) ∈ B := by rw [hBu]; trivial
  exact hb

/-- A compact continuous curve with local level coverage is the entire
connected level component. This keeps the actual curve image in the
conclusion; simplicity and a circle parametrisation are separate. -/
theorem compact_curve_eq_levelComponent
    {T X Y : Type*} [TopologicalSpace T] [CompactSpace T] [PreconnectedSpace T]
    [TopologicalSpace X] [T2Space X]
    (c : T → X) (hc : Continuous c) (t : T) (u : X → Y)
    (hlevel : ∀ s, u (c s) = u (c t))
    (hlocal : ∀ s, ∃ V : Set X, IsOpen V ∧ c s ∈ V ∧
      {z | u z = u (c s)} ∩ V ⊆ range c) :
    range c = levelComponent u (c t) := by
  apply closed_connected_locally_full_level_eq_component u (range c) (c t)
    ⟨t, rfl⟩ (isCompact_range hc).isClosed (isPreconnected_range hc)
  · rintro y ⟨s, rfl⟩
    exact hlevel s
  · rintro y ⟨s, rfl⟩
    exact hlocal s

end MCWDClassification
