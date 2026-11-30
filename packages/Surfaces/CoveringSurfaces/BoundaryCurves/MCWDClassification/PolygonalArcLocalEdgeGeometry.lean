module
public import MCWDClassification.PolygonalArcInteriorVertexGerms
public import MCWDClassification.PolygonalAnalyticArcCharts

@[expose] public section
noncomputable section
open Set Metric Filter Function Schoenflies
open scoped Topology
namespace MCWDClassification

/-- Finite compact nonincident edges can be excluded on ONE actual
neighbourhood; the original carrier then agrees with the specified edge. -/
theorem preArc_locally_one_edge_of_no_other {n : ℕ} (A : PreArc n)
    (i : ℕ) (hi : i ≤ n) {p : Plane}
    (hother : ∀ k,k ≤ n → k ≠ i → p ∉ A.edge k) :
    ∀ᶠ x in 𝓝 p,x ∈ A.carrier ↔ x ∈ A.edge i := by
  classical
  let s := (Finset.range (n+1)).erase i
  let B := ⋃ k ∈ s,A.edge k
  have hB : IsClosed B := isClosed_biUnion_finset (fun _ _ => (Schoenflies.isCompact_segment _ _).isClosed)
  have hpB : p ∉ B := by
    intro hp
    obtain ⟨k,hk,hpk⟩ := mem_iUnion₂.mp hp
    have hkn := Finset.mem_range.mp (Finset.mem_of_mem_erase hk)
    exact hother k (by omega) (Finset.ne_of_mem_erase hk) hpk
  filter_upwards [hB.isOpen_compl.mem_nhds hpB] with x hx
  constructor
  · intro hxA
    obtain ⟨k,hkn,hxk⟩ := PreArc.mem_carrier_iff.mp hxA
    by_cases hki : k = i
    · exact hki ▸ hxk
    · exact False.elim (hx (mem_iUnion₂.mpr
        ⟨k,Finset.mem_erase.mpr ⟨hki,Finset.mem_range.mpr (by omega)⟩,hxk⟩))
  · intro hxi
    exact A.edge_subset_carrier hi hxi

/-- Every nonvertex point of the SAME actual polygonal arc is in a genuine
open straight edge and has exactly its local germ. The padded infinite
vertex sequence is restricted to the ACTUAL finite index range. -/
theorem preArc_nonvertex_locally_one_edge {n : ℕ} (A : PreArc n) {p : Plane}
    (hp : p ∈ A.carrier) (hpv : p ∉ A.vertex '' Iic (n+1)) :
    ∃ i,i ≤ n ∧ p ∈ openSegment ℝ (A.vertex i) (A.vertex (i+1)) ∧
      ∀ᶠ x in 𝓝 p,x ∈ A.carrier ↔ x ∈ A.edge i := by
  obtain ⟨i,hi,hpi⟩ := PreArc.mem_carrier_iff.mp hp
  have hleft : A.vertex i ≠ p := fun h => hpv ⟨i,show i ≤ n+1 by omega,h⟩
  have hright : A.vertex (i+1) ≠ p := fun h => hpv ⟨i+1,show i+1 ≤ n+1 by omega,h⟩
  refine ⟨i,hi,mem_openSegment_of_ne_left_right hleft hright hpi,?_⟩
  apply preArc_locally_one_edge_of_no_other A i hi
  intro k hk hki hpk
  have hh := A.edges_meet i hi k hk (Ne.symm hki) ⟨hpi,hpk⟩
  rcases hh with hh | hh
  · exact hleft hh.symm
  · exact hright hh.symm

/-- TRUE target endpoints have one-segment germs, derived from the same
original injective list. These are distinct from interior two-segment
vertices, which retain full real-line charts. -/
theorem preArc_endpoint_segment_germs {n : ℕ} (A : PreArc n) :
    (∀ᶠ x in 𝓝 (A.vertex 0),x ∈ A.carrier ↔ x ∈ segment ℝ (A.vertex 0) (A.vertex 1)) ∧
    (∀ᶠ x in 𝓝 (A.vertex (n+1)),x ∈ A.carrier ↔
      x ∈ segment ℝ (A.vertex (n+1)) (A.vertex n)) := by
  constructor
  · apply preArc_locally_one_edge_of_no_other A 0 (by omega)
    intro k hk hk0 hp
    have hh := A.edges_meet k hk 0 (by omega) hk0 ⟨hp,left_mem_segment ℝ _ _⟩
    rcases hh with hh | hh <;> have := A.vertex_inj hh <;> omega
  · have hg := preArc_locally_one_edge_of_no_other A n le_rfl (p := A.vertex (n+1)) (by
      intro k hk hkn hp
      have hh := A.edges_meet k hk n le_rfl hkn ⟨hp,right_mem_segment ℝ _ _⟩
      rcases hh with hh | hh <;> have := A.vertex_inj hh <;> omega)
    simpa only [PreArc.edge,segment_symm] using hg

end MCWDClassification

