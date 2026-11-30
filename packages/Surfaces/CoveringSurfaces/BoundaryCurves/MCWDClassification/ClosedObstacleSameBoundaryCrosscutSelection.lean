module
public import MCWDClassification.ClosedObstacleJordanCrosscutSelection
@[expose] public section
noncomputable section
open Set Function Schoenflies
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
namespace MCWDClassification

/-- Select the final proper polygonal cut with TWO DISTINCT fresh points
on the SAME ORIGINAL boundary, avoiding every previous closed cut. The
second point avoids the first by an actual finite forbidden set. No
Jordan frontier of the current slit domain or accessible points assumed. -/
theorem exists_polygonal_crosscut_on_original_boundary_off_obstacle
    {Ω : Set Plane} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (s : Finset (Set Plane)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s,C)
    (O : Set Plane) (hO : IsClosed O) (hWc : IsConnected (Ω \ O))
    {C : Set Plane} (hC : C ∈ s) (hCO : (C ∩ O).Finite) :
    ∃ p ∈ C,∃ q ∈ C,p ≠ q ∧ ∃ P : Set Plane,IsPolygonal P ∧
      IsArcBetween P p q ∧ P \ {p,q} ⊆ Ω \ O ∧
      P ∩ frontier Ω = {p,q} ∧ Disjoint P O ∧ C ∩ P = {p,q} ∧ P ⊆ closure Ω ∧
      ∃ (ws : List Plane) (hws : ws ≠ []),P = poly ws ∧
        ws.head hws = p ∧ ws.getLast hws = q ∧
        ∃ m : ℕ,∃ B : PreArc m,B.carrier = P ∧ B.vertex 0 = p ∧ B.vertex (m+1) = q := by
  obtain ⟨p,hp,hpO,hpa⟩ := exists_strong_accessible_original_jordan_member_off_obstacle
    hΩ hΩk s hJ hdis hfront O hO hC hCO
  have hCF : C ⊆ frontier Ω := fun z hz => hfront.symm ▸ mem_iUnion₂.mpr ⟨C,hC,hz⟩
  have hpNot : p ∉ Ω := fun h => (hCF hp).2 (hΩ.interior_eq.symm ▸ h)
  have hCPfinite : (C ∩ (O ∪ {p})).Finite := by
    rw [inter_union_distrib_left]
    exact hCO.union ((finite_singleton p).subset inter_subset_right)
  obtain ⟨q,hq,hqO',hqa⟩ := exists_strong_accessible_original_jordan_member_off_obstacle
    hΩ hΩk s hJ hdis hfront (O ∪ {p}) (hO.union isClosed_singleton) hC hCPfinite
  have hqO : q ∉ O := fun h => hqO' (Or.inl h)
  have hpq : p ≠ q := by
    intro h
    exact hqO' (Or.inr (h ▸ mem_singleton p))
  have hWeq : Ω \ (O ∪ {p}) = Ω \ O := by
    ext z
    constructor
    · intro hz
      exact ⟨hz.1,fun h => hz.2 (Or.inl h)⟩
    · intro hz
      refine ⟨hz.1,?_⟩
      rintro (h | h)
      · exact hz.2 h
      · have he : z = p := mem_singleton_iff.mp h
        exact hpNot (he ▸ hz.1)
  rw [hWeq] at hqa
  have hW : IsOpen (Ω \ O) := hΩ.sdiff hO
  have hWF : Disjoint (Ω \ O) (frontier Ω) := disjoint_left.mpr (fun z hz hzf =>
    hzf.2 (hΩ.interior_eq.symm ▸ hz.1))
  obtain ⟨ws,hws,hhead,hlast,hinside,harc,hmeet⟩ := exists_crosscut_of_polyAccessible
    hW hWc.isPreconnected hWF hpq (hCF hp) (hCF hq) hpa.polyAccessible hqa.polyAccessible
  let P := poly ws
  have hpoly : IsPolygonal P := ⟨ws,rfl⟩
  have hPO : Disjoint P O := by
    rw [disjoint_left]
    intro z hz hzO
    by_cases hzp : z = p
    · exact hpO (hzp ▸ hzO)
    by_cases hzq : z = q
    · exact hqO (hzq ▸ hzO)
    have hnot : z ∉ ({p,q} : Set Plane) := by
      simpa only [mem_insert_iff,mem_singleton_iff,not_or] using And.intro hzp hzq
    exact (hinside ⟨hz,hnot⟩).2 hzO
  have hCP : C ∩ P = {p,q} := by
    apply Subset.antisymm
    · exact fun z hz => hmeet ▸ ⟨hz.2,hCF hz.1⟩
    · intro z hz
      rcases mem_insert_iff.mp hz with h | h
      · subst z
        exact ⟨hp,harc.left_mem⟩
      · have he : z = q := mem_singleton_iff.mp h
        subst z
        exact ⟨hq,harc.right_mem⟩
  have hclosure : P ⊆ closure Ω := by
    intro z hz
    by_cases he : z ∈ ({p,q} : Set Plane)
    · have hzF : z ∈ frontier Ω := by
        rcases mem_insert_iff.mp he with h | h
        · exact h ▸ hCF hp
        · exact mem_singleton_iff.mp h ▸ hCF hq
      exact frontier_subset_closure hzF
    · exact subset_closure (hinside ⟨hz,he⟩).1
  obtain ⟨m,B,hBcar,hB0,hB1,_⟩ := exists_preArc_with_interior_corner_germs harc hpoly
  exact ⟨p,hp,q,hq,hpq,P,hpoly,harc,hinside,hmeet,hPO,hCP,hclosure,
    ws,hws,rfl,hhead,hlast,m,B,hBcar,hB0,hB1⟩

end MCWDClassification

