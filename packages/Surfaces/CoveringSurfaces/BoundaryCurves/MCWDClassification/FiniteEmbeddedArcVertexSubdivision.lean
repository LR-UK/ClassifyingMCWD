module
public import MCWDClassification.FiniteUnitIntervalCutSubdivision
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Lattice.Image

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification

/-- The actual parameters at which an embedded unit arc meets a finite
vertex set form a finite cut set. The endpoints are included explicitly. -/
theorem exists_finite_embedded_arc_vertex_parameters
    {K : Type*} (γ : ℝ → K) (hγ : InjOn γ (Icc 0 1))
    (V : Set K) (hV : V.Finite) (h0 : γ 0 ∈ V) (h1 : γ 1 ∈ V) :
    ∃ T : Finset ℝ, 0 ∈ T ∧ 1 ∈ T ∧ (T : Set ℝ) ⊆ Icc 0 1 ∧
      ∀ t, t ∈ T ↔ t ∈ Icc 0 1 ∧ γ t ∈ V := by
  classical
  have hfin : {t | t ∈ Icc (0 : ℝ) 1 ∧ γ t ∈ V}.Finite :=
    Set.Finite.of_injOn (fun _ ht => ht.2)
      (hγ.mono (fun _ ht => ht.1)) hV
  refine ⟨hfin.toFinset,?_,?_,?_,?_⟩
  · exact hfin.mem_toFinset.mpr ⟨⟨le_rfl,zero_le_one⟩,h0⟩
  · exact hfin.mem_toFinset.mpr ⟨⟨zero_le_one,le_rfl⟩,h1⟩
  · intro t ht
    exact (hfin.mem_toFinset.mp ht).1
  · intro t
    exact hfin.mem_toFinset

/-- Splitting an ACTUAL injective arc at every specified finite vertex
constructs consecutive parameter intervals. The closed images cover the
original carrier exactly, all subarc endpoints are vertices, no open
subarc image contains a vertex, and distinct open subarc images are
disjoint. This is not an assumed finite graph subdivision. -/
theorem finite_embedded_arc_subdivision_at_vertices
    {K : Type*} (γ : ℝ → K) (hγ : InjOn γ (Icc 0 1))
    (V : Set K) (hV : V.Finite) (h0 : γ 0 ∈ V) (h1 : γ 1 ∈ V) :
    ∃ E : Finset (ℝ × ℝ),
      (∀ q ∈ E, 0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ 1 ∧
        γ q.1 ∈ V ∧ γ q.2 ∈ V ∧ Disjoint (γ '' Ioo q.1 q.2) V) ∧
      (⋃ q ∈ E, γ '' Icc q.1 q.2) = γ '' Icc 0 1 ∧
      (⋃ q ∈ E, γ '' Ioo q.1 q.2) = (γ '' Icc 0 1) \ V ∧
      ∀ q ∈ E, ∀ p ∈ E, q ≠ p →
        Disjoint (γ '' Ioo q.1 q.2) (γ '' Ioo p.1 p.2) := by
  classical
  obtain ⟨T,hT0,hT1,hTI,hTm⟩ :=
    exists_finite_embedded_arc_vertex_parameters γ hγ V hV h0 h1
  obtain ⟨E,hEm,hclosed,hopen,hdis⟩ :=
    exists_finite_unit_interval_subdivision_at_cuts T hT0 hT1 hTI
  have hgap (q) (hq : q ∈ E) := (hEm q).mp hq
  have hsub (q) (hq : q ∈ E) : Icc q.1 q.2 ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (hTI (hgap q hq).1).1 (hTI (hgap q hq).2.1).2
  refine ⟨E,?_,?_,?_,?_⟩
  · intro q hq
    have hh := hgap q hq
    refine ⟨(hTI hh.1).1,hh.2.2.1,(hTI hh.2.1).2,
      ((hTm q.1).mp hh.1).2,((hTm q.2).mp hh.2.1).2,?_⟩
    apply disjoint_left.mpr
    rintro y ⟨t,ht,rfl⟩ hy
    exact hh.2.2.2 t ((hTm t).mpr ⟨hsub q hq (Ioo_subset_Icc_self ht),hy⟩) ht
  · rw [← image_iUnion₂,hclosed]
  · rw [← image_iUnion₂,hopen]
    ext y
    constructor
    · rintro ⟨t,⟨ht,htT⟩,rfl⟩
      exact ⟨mem_image_of_mem γ ht,fun hy => htT ((hTm t).mpr ⟨ht,hy⟩)⟩
    · rintro ⟨⟨t,ht,rfl⟩,hy⟩
      exact ⟨t,⟨ht,fun htT => hy ((hTm t).mp htT).2⟩,rfl⟩
  · intro q hq p hp hqp
    apply disjoint_left.mpr
    rintro y ⟨t,ht,hty⟩ ⟨s,hs,hsy⟩
    have hts := hγ (hsub q hq (Ioo_subset_Icc_self ht))
      (hsub p hp (Ioo_subset_Icc_self hs)) (hty.trans hsy.symm)
    exact disjoint_left.mp (hdis q hq p hp hqp) ht (hts.symm ▸ hs)
end MCWDClassification