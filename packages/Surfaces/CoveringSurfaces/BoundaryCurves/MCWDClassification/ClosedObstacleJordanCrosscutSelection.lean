module
public import MCWDClassification.ClosedObstacleJordanAccess
@[expose] public section
noncomputable section
open Set Filter Function Schoenflies
open scoped Topology
namespace MCWDClassification

/-- Select an ACTUAL next polygonal connector between specified ORIGINAL
frontier members, disjoint from ALL old closed cuts. Fresh endpoint access
is derived from finite boundary hits; the current slit domain only needs
to be connected, never to have Jordan frontier/closure. The same original
carrier, raw list and injective PreArc presentation are retained. This is
topological selection; branch-value avoidance/global q-system are separate. -/
theorem exists_polygonal_crosscut_between_original_frontiers_off_obstacle
    {Ω : Set Plane} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (s : Finset (Set Plane)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s,C)
    (O : Set Plane) (hO : IsClosed O) (hWc : IsConnected (Ω \ O))
    {C D : Set Plane} (hC : C ∈ s) (hD : D ∈ s) (hCD : C ≠ D)
    (hCO : (C ∩ O).Finite) (hDO : (D ∩ O).Finite) :
    ∃ p ∈ C,∃ q ∈ D,p ≠ q ∧ ∃ P : Set Plane,IsPolygonal P ∧
      IsArcBetween P p q ∧ P \ {p,q} ⊆ Ω \ O ∧
      P ∩ frontier Ω = {p,q} ∧ Disjoint P O ∧ C ∩ P = {p} ∧ D ∩ P = {q} ∧
      (∀ E ∈ s,E ≠ C → E ≠ D → Disjoint E P) ∧ P ⊆ closure Ω ∧
      ∃ (ws : List Plane) (hws : ws ≠ []),P = poly ws ∧
        ws.head hws = p ∧ ws.getLast hws = q ∧
        ∃ m : ℕ,∃ B : PreArc m,B.carrier = P ∧ B.vertex 0 = p ∧ B.vertex (m+1) = q := by
  obtain ⟨p,hp,hpO,hpa⟩ := exists_strong_accessible_original_jordan_member_off_obstacle
    hΩ hΩk s hJ hdis hfront O hO hC hCO
  obtain ⟨q,hq,hqO,hqa⟩ := exists_strong_accessible_original_jordan_member_off_obstacle
    hΩ hΩk s hJ hdis hfront O hO hD hDO
  have hpq : p ≠ q := fun he => disjoint_left.mp (hdis C hC D hD hCD) hp (he ▸ hq)
  have hCF : C ⊆ frontier Ω := fun z hz => hfront.symm ▸ mem_iUnion₂.mpr ⟨C,hC,hz⟩
  have hDF : D ⊆ frontier Ω := fun z hz => hfront.symm ▸ mem_iUnion₂.mpr ⟨D,hD,hz⟩
  let W := Ω \ O
  have hW : IsOpen W := hΩ.sdiff hO
  have hWF : Disjoint W (frontier Ω) := disjoint_left.mpr (fun z hz hzf =>
    hzf.2 (hΩ.interior_eq.symm ▸ hz.1))
  obtain ⟨ws,hws,hhead,hlast,hinside,harc,hmeet⟩ := exists_crosscut_of_polyAccessible
    hW hWc.isPreconnected hWF hpq (hCF hp) (hDF hq) hpa.polyAccessible hqa.polyAccessible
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
  have hCP : C ∩ P = {p} := by
    ext z
    constructor
    · intro hz
      have hh : z ∈ ({p,q} : Set Plane) := hmeet ▸ ⟨hz.2,hCF hz.1⟩
      rcases mem_insert_iff.mp hh with rfl | hh
      · exact mem_singleton _
      · have heq : z = q := mem_singleton_iff.mp hh
        subst z
        exact False.elim (disjoint_left.mp (hdis C hC D hD hCD) hz.1 hq)
    · rintro rfl
      exact ⟨hp,harc.left_mem⟩
  have hDP : D ∩ P = {q} := by
    ext z
    constructor
    · intro hz
      have hh : z ∈ ({p,q} : Set Plane) := hmeet ▸ ⟨hz.2,hDF hz.1⟩
      rcases mem_insert_iff.mp hh with rfl | hh
      · exact False.elim (disjoint_left.mp (hdis C hC D hD hCD) hp hz.1)
      · exact hh
    · rintro rfl
      exact ⟨hq,harc.right_mem⟩
  have hothers : ∀ E ∈ s,E ≠ C → E ≠ D → Disjoint E P := by
    intro E hE hEC hED
    rw [disjoint_left]
    intro z hzE hzP
    have hzF : z ∈ frontier Ω := hfront.symm ▸ mem_iUnion₂.mpr ⟨E,hE,hzE⟩
    have hh : z ∈ ({p,q} : Set Plane) := hmeet ▸ ⟨hzP,hzF⟩
    rcases mem_insert_iff.mp hh with rfl | hh
    · exact disjoint_left.mp (hdis E hE C hC hEC) hzE hp
    · have heq : z = q := mem_singleton_iff.mp hh
      subst z
      exact disjoint_left.mp (hdis E hE D hD hED) hzE hq
  have hclosure : P ⊆ closure Ω := by
    intro z hz
    by_cases hzp : z = p
    · exact hzp.symm ▸ (hCF hp).1
    by_cases hzq : z = q
    · exact hzq.symm ▸ (hDF hq).1
    have hnot : z ∉ ({p,q} : Set Plane) := by
      simpa only [mem_insert_iff,mem_singleton_iff,not_or] using And.intro hzp hzq
    exact subset_closure (hinside ⟨hz,hnot⟩).1
  obtain ⟨m,B,hcarrier,h0,h1,_⟩ := exists_preArc_with_interior_corner_germs harc hpoly
  exact ⟨p,hp,q,hq,hpq,P,hpoly,harc,hinside,hmeet,hPO,hCP,hDP,hothers,hclosure,
    ws,hws,rfl,hhead,hlast,m,B,hcarrier,h0,h1⟩

end MCWDClassification

