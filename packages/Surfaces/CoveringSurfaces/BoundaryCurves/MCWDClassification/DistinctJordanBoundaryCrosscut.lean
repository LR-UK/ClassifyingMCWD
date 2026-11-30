module
public import MCWDClassification.CompactFrontierSeparation
public import Schoenflies.AccessibleJoin

@[expose] public section
noncomputable section
open Set Function Schoenflies
open scoped Topology
namespace MCWDClassification

/-- Each SPECIFIED member of a finite disjoint compact Jordan frontier
has an actual strongly accessible point from the same domain. Accessibility
is derived from the existing dense nearest-point construction, not assumed
as a boundary chart or access arc. -/
theorem exists_strong_accessible_on_finite_jordan_frontier_member
    {Ω : Set Plane} (hΩ : IsOpen Ω)
    (hΩk : IsCompact (closure Ω))
    (s : Finset (Set Plane)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s,C)
    {C : Set Plane} (hC : C ∈ s) :
    ∃ p ∈ C,StronglyAccessible Ω p := by
  classical
  obtain ⟨p,hpC⟩ := (hJ C hC).isConnected.nonempty
  have hCF : C ⊆ frontier Ω := fun x hx => hfront.symm ▸ mem_iUnion₂.mpr ⟨C,hC,hx⟩
  have hK : IsCompact (frontier Ω) :=
    hΩk.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hΩF : Ω ⊆ (frontier Ω)ᶜ := by
    intro x hx hxF
    exact hxF.2 (hΩ.interior_eq.symm ▸ hx)
  have hmax : ∀ q ∈ Ω,connectedComponentIn (frontier Ω)ᶜ q ⊆ Ω := by
    intro q hq
    simpa only [hΩ.interior_eq] using
      connectedComponentIn_compl_frontier_subset_interior Ω (hΩ.interior_eq.symm ▸ hq)
  obtain ⟨A,hAF,_,haccess,hdense⟩ := exists_countable_dense_stronglyAccessible hK
    ⟨p,hCF hpC⟩ hΩ hΩF hmax frontier_subset_closure
  let O := ⋃ D ∈ s.erase C,D
  have hOc : IsClosed O := isClosed_biUnion_finset
    (fun D hDs => (hJ D (Finset.mem_of_mem_erase hDs)).isClosed)
  have hpO : p ∉ O := by
    intro hpO
    obtain ⟨D,hDs,hpD⟩ := mem_iUnion₂.mp hpO
    exact disjoint_left.mp (hdis C hC D (Finset.mem_of_mem_erase hDs)
      (Finset.ne_of_mem_erase hDs).symm) hpC hpD
  obtain ⟨a,haO,haA⟩ := mem_closure_iff.mp (hdense (hCF hpC)) Oᶜ hOc.isOpen_compl hpO
  have haC : a ∈ C := by
    obtain ⟨D,hDs,haD⟩ := mem_iUnion₂.mp (hfront ▸ hAF haA)
    by_cases hDC : D = C
    · exact hDC ▸ haD
    · exact False.elim (haO (mem_iUnion₂.mpr ⟨D,Finset.mem_erase.mpr ⟨hDC,hDs⟩,haD⟩))
  exact ⟨a,haC,haccess a haA⟩

/-- TWO SPECIFIED DISTINCT frontier components can be joined by an ACTUAL
simple polygonal crosscut. The whole same carrier meets the original
frontier exactly in its two endpoints and its remaining points lie inside
Ω. Existing accessible-endpoint joining is reused without assuming access
arcs or a crosscut. This does NOT assert connectedness after cutting or a
hole-merging/family/Euler conclusion; branch-value avoidance is separate. -/
theorem exists_polygonal_crosscut_between_distinct_jordan_frontiers
    {Ω : Set Plane} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩk : IsCompact (closure Ω))
    (s : Finset (Set Plane)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s,C)
    {C D : Set Plane} (hC : C ∈ s) (hD : D ∈ s) (hCD : C ≠ D) :
    ∃ p ∈ C,∃ q ∈ D,p ≠ q ∧ ∃ P : Set Plane,IsPolygonal P ∧
      IsArcBetween P p q ∧ P \ {p,q} ⊆ Ω ∧
      P ∩ frontier Ω = {p,q} ∧ P ⊆ closure Ω ∧
      ∃ (ws : List Plane) (hws : ws ≠ []),P = poly ws ∧
        ws.head hws = p ∧ ws.getLast hws = q := by
  obtain ⟨p,hp,hpa⟩ := exists_strong_accessible_on_finite_jordan_frontier_member
    hΩ hΩk s hJ hdis hfront hC
  obtain ⟨q,hq,hqa⟩ := exists_strong_accessible_on_finite_jordan_frontier_member
    hΩ hΩk s hJ hdis hfront hD
  have hpq : p ≠ q := fun he => disjoint_left.mp (hdis C hC D hD hCD) hp (he ▸ hq)
  have hpF : p ∈ frontier Ω := hfront.symm ▸ mem_iUnion₂.mpr ⟨C,hC,hp⟩
  have hqF : q ∈ frontier Ω := hfront.symm ▸ mem_iUnion₂.mpr ⟨D,hD,hq⟩
  have hΩF : Disjoint Ω (frontier Ω) := disjoint_left.mpr (fun x hx hxf =>
    hxf.2 (hΩ.interior_eq.symm ▸ hx))
  obtain ⟨ws,hws,hhead,hlast,hinside,harc,hmeet⟩ := exists_crosscut_of_polyAccessible
    hΩ hΩc.isPreconnected hΩF hpq hpF hqF hpa.polyAccessible hqa.polyAccessible
  refine ⟨p,hp,q,hq,hpq,poly ws,⟨ws,rfl⟩,harc,hinside,hmeet,?_,⟨ws,hws,rfl,hhead,hlast⟩⟩
  intro x hx
  by_cases hxp : x = p
  · exact hxp.symm ▸ hpF.1
  by_cases hxq : x = q
  · exact hxq.symm ▸ hqF.1
  apply subset_closure
  apply hinside
  exact ⟨hx,by simpa only [mem_insert_iff,mem_singleton_iff,not_or] using And.intro hxp hxq⟩

end MCWDClassification

