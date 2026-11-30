module
public import MCWDClassification.ProperLevelLeaves
public import MCWDClassification.External.FunctionTheory.LocallyFiniteSeparation

@[expose] public section
open Set Function
namespace MCWDClassification

/-- Distinct whole level leaves are disjoint. -/
theorem disjoint_levelComponents_of_ne
    {X Y : Type*} [TopologicalSpace X] (u : X → Y) (a b : X)
    (hne : levelComponent u a ≠ levelComponent u b) :
    Disjoint (levelComponent u a) (levelComponent u b) := by
  apply disjoint_left.mpr
  intro x hx hy
  exact hne ((levelComponent_eq_of_mem u hx).trans (levelComponent_eq_of_mem u hy).symm)

/-- Each connected component of a finite union of whole continuous level
leaves is itself a whole leaf. Repeated descriptions of a leaf do not
create extra components. -/
theorem connectedComponentIn_finite_leaf_union
    {X : Type*} [TopologicalSpace X] (u : X → ℝ) (hu : Continuous u)
    (S : Set (Set X)) (hS : S.Finite)
    (hleaf : ∀ L ∈ S, ∃ a, L = levelComponent u a)
    (x : X) (hx : x ∈ ⋃₀ S) :
    connectedComponentIn (⋃₀ S) x = levelComponent u x := by
  classical
  let : Fintype S := hS.fintype
  have hclosed : ∀ L : S, IsClosed L.val := by
    intro L
    obtain ⟨a, ha⟩ := hleaf L.val L.property
    rw [ha]
    exact isClosed_levelComponent u hu a
  have hdis : Pairwise (fun L T : S => Disjoint L.val T.val) := by
    intro L T hne
    obtain ⟨a, ha⟩ := hleaf L.val L.property
    obtain ⟨b, hb⟩ := hleaf T.val T.property
    rw [ha, hb]
    apply disjoint_levelComponents_of_ne
    intro he
    apply hne
    exact Subtype.ext (ha.trans (he.trans hb.symm))
  obtain ⟨L, hLS, hxL⟩ := mem_sUnion.mp hx
  obtain ⟨a, ha⟩ := hleaf L hLS
  have he : L = levelComponent u x := ha.trans (levelComponent_eq_of_mem u (ha ▸ hxL))
  have hcover : connectedComponentIn (⋃₀ S) x ⊆ ⋃ L : S, L.val := by
    intro y hy
    obtain ⟨T, hTS, hyT⟩ := mem_sUnion.mp (connectedComponentIn_subset (⋃₀ S) x hy)
    exact mem_iUnion.mpr ⟨⟨T, hTS⟩, hyT⟩
  have hsub := FunctionTheory.preconnected_subset_member_of_locallyFinite_disjoint_closed
    (fun L : S => L.val) hclosed (locallyFinite_of_finite _) hdis
    isPreconnected_connectedComponentIn hcover (mem_connectedComponentIn hx)
    (i := (⟨L, hLS⟩ : S)) hxL
  apply subset_antisymm
  · exact he ▸ hsub
  · apply (isConnected_levelComponent u x).isPreconnected.subset_connectedComponentIn
      (mem_levelComponent u x)
    intro y hy
    exact mem_sUnion.mpr ⟨L, hLS, he.symm ▸ hy⟩

end MCWDClassification
