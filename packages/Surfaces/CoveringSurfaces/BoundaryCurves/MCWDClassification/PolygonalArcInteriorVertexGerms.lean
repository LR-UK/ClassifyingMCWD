module
public import Schoenflies.PolyArcRealize
public import MCWDClassification.TwoSegmentInteriorCornerCharts

@[expose] public section
noncomputable section
open Set Metric Filter Function Schoenflies
open scoped Topology
namespace MCWDClassification

/-- The ORIGINAL injective ordered PreArc vertex list has the exact two
incident segment germ at every genuine INTERIOR vertex. All other actual
edges are removed by one finite closed-set neighbourhood. -/
theorem preArc_interior_vertex_two_segment_germ {n : ℕ} (A : PreArc n)
    (i : ℕ) (hi : i < n) :
    ∀ᶠ x in 𝓝 (A.vertex (i+1)),x ∈ A.carrier ↔
      x ∈ segment ℝ (A.vertex (i+1)) (A.vertex i) ∪
        segment ℝ (A.vertex (i+1)) (A.vertex (i+2)) := by
  classical
  let s := (Finset.range (n+1)).filter (fun k => k ≠ i ∧ k ≠ i+1)
  let B := ⋃ k ∈ s,A.edge k
  have hB : IsClosed B := isClosed_biUnion_finset (fun k _ => (Schoenflies.isCompact_segment _ _).isClosed)
  have hpB : A.vertex (i+1) ∉ B := by
    intro hp
    obtain ⟨k,hk,hpk⟩ := mem_iUnion₂.mp hp
    obtain ⟨hkn,hki,hki1⟩ := Finset.mem_filter.mp hk
    have hkbound : k ≤ n := by have hh := Finset.mem_range.mp hkn;omega
    exact A.vertex_notMem_edge hi hkbound hki hki1 hpk
  filter_upwards [hB.isOpen_compl.mem_nhds hpB] with x hx
  constructor
  · intro hxA
    obtain ⟨k,hkn,hxk⟩ := PreArc.mem_carrier_iff.mp hxA
    have hkcases : k = i ∨ k = i+1 := by
      by_contra hh
      have hki : k ≠ i := fun h => hh (Or.inl h)
      have hki1 : k ≠ i+1 := fun h => hh (Or.inr h)
      exact hx (mem_iUnion₂.mpr ⟨k,Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega),hki,hki1⟩,hxk⟩)
    rcases hkcases with rfl | rfl
    · exact Or.inl (by simpa only [PreArc.edge,segment_symm] using hxk)
    · exact Or.inr (by simpa only [PreArc.edge,Nat.add_assoc] using hxk)
  · rintro (hxL | hxR)
    · exact A.edge_subset_carrier (i := i) (by omega) (by simpa only [PreArc.edge,segment_symm] using hxL)
    · exact A.edge_subset_carrier (i := i+1) (by omega) (by simpa only [PreArc.edge,Nat.add_assoc] using hxR)

/-- The two ACTUAL adjacent branches meet exactly at the interior vertex;
nondegeneracy is inherited from the original injective vertex list. -/
theorem preArc_interior_vertex_segment_geometry {n : ℕ} (A : PreArc n)
    (i : ℕ) (hi : i < n) :
    A.vertex (i+1) ≠ A.vertex i ∧ A.vertex (i+1) ≠ A.vertex (i+2) ∧
      segment ℝ (A.vertex (i+1)) (A.vertex i) ∩
        segment ℝ (A.vertex (i+1)) (A.vertex (i+2)) = {A.vertex (i+1)} := by
  have hleft : A.vertex (i+1) ≠ A.vertex i := A.vertex_inj.ne (by omega)
  have hright : A.vertex (i+1) ≠ A.vertex (i+2) := A.vertex_inj.ne (by omega)
  refine ⟨hleft,hright,Subset.antisymm ?_ ?_⟩
  · intro x hx
    have hx0 : x ∈ A.edge i := by simpa only [PreArc.edge,segment_symm] using hx.1
    have hx1 : x ∈ A.edge (i+1) := by simpa only [PreArc.edge,Nat.add_assoc] using hx.2
    have h0 := A.edges_meet i (by omega) (i+1) (by omega) (by omega) ⟨hx0,hx1⟩
    have h1 := A.edges_meet (i+1) (by omega) i (by omega) (by omega) ⟨hx1,hx0⟩
    simp only [mem_insert_iff,mem_singleton_iff] at h0 h1 ⊢
    rcases h0 with h0 | h0
    · rcases h1 with h1 | h1
      · exact h1
      · exact False.elim ((A.vertex_inj.ne (by omega : i ≠ i+1+1)) (h0.symm.trans h1))
    · exact h0
  · rintro x rfl
    exact ⟨left_mem_segment ℝ _ _,left_mem_segment ℝ _ _⟩

/-- Construct a GENUINE injective ordered vertex presentation of the SAME
original polygonal arc and derive every interior-vertex corner germ.
The original set/endpoints, not a selected subarc, are retained exactly. -/
theorem exists_preArc_with_interior_corner_germs {P : Set Plane} {a b : Plane}
    (hP : IsArcBetween P a b) (hpoly : IsPolygonal P) :
    ∃ n : ℕ,∃ A : PreArc n,A.carrier = P ∧ A.vertex 0 = a ∧ A.vertex (n+1) = b ∧
      ∀ i,i < n → A.vertex (i+1) ≠ A.vertex i ∧ A.vertex (i+1) ≠ A.vertex (i+2) ∧
        segment ℝ (A.vertex (i+1)) (A.vertex i) ∩
          segment ℝ (A.vertex (i+1)) (A.vertex (i+2)) = {A.vertex (i+1)} ∧
        ∀ᶠ x in 𝓝 (A.vertex (i+1)),x ∈ P ↔
          x ∈ segment ℝ (A.vertex (i+1)) (A.vertex i) ∪
            segment ℝ (A.vertex (i+1)) (A.vertex (i+2)) := by
  obtain ⟨n,A,hcarrier,h0,h1⟩ := exists_preArc_of_isArcBetween hP hpoly
  refine ⟨n,A,hcarrier,h0,h1,?_⟩
  intro i hi
  obtain ⟨hL,hR,hmeet⟩ := preArc_interior_vertex_segment_geometry A i hi
  refine ⟨hL,hR,hmeet,?_⟩
  simpa only [hcarrier] using preArc_interior_vertex_two_segment_germ A i hi

end MCWDClassification


