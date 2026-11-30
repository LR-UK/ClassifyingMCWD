module
public import MCWDClassification.ExplicitOpenEdgeIntersections
public import MCWDClassification.ExplicitOpenEmbeddedIntervalGeometry
public import Mathlib.Data.Set.Lattice.Image

@[expose] public section
noncomputable section
open Set Function Topology
namespace MCWDClassification

/-- Deduplicate finitely many ACTUAL closure carriers of explicit open
edges. The original union and the recovered open edges are retained;
distinct carriers meet only at vertices. No finite graph is assumed. -/
theorem finite_explicit_open_edge_carrier_deduplication
    {K ι : Type*} [TopologicalSpace K] (s : Finset ι) (O : ι → Set K) (V : Set K)
    (ho : ∀ i ∈ s,IsOpen (O i)) (hc : ∀ i ∈ s,IsPreconnected (O i))
    (hf : ∀ i ∈ s,frontier (O i) ⊆ V) (hv : ∀ i ∈ s,Disjoint (O i) V) :
    ∃ F : Finset (Set K),F = s.image (fun i => closure (O i)) ∧
      (⋃ A ∈ F,A) = ⋃ i ∈ s,closure (O i) ∧
      (∀ A ∈ F,IsClosed A ∧ IsOpen (A \ V) ∧ IsPreconnected (A \ V) ∧
        closure (A \ V) = A ∧ Disjoint (A \ V) V ∧ frontier (A \ V) ⊆ V ∧
        ∃ i ∈ s,A = closure (O i) ∧ A \ V = O i) ∧
      ∀ A ∈ F,∀ B ∈ F,A ≠ B → Disjoint (A \ V) (B \ V) ∧ A ∩ B ⊆ V := by
  classical
  let F := s.image (fun i => closure (O i))
  have hedge (i) (hi : i ∈ s) : closure (O i) \ V = O i :=
    (explicit_open_edge_eq_closure_sdiff_vertices (ho i hi) (hf i hi) (hv i hi)).symm
  refine ⟨F,rfl,?_,?_,?_⟩
  · apply Subset.antisymm
    · intro x hx
      obtain ⟨A,hA,hxA⟩ := mem_iUnion₂.mp hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hA
      exact mem_iUnion₂.mpr ⟨i,hi,hxA⟩
    · intro x hx
      obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨closure (O i),Finset.mem_image.mpr ⟨i,hi,rfl⟩,hxi⟩
  · intro A hA
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hA
    rw [hedge i hi]
    exact ⟨isClosed_closure,ho i hi,hc i hi,rfl,hv i hi,hf i hi,i,hi,rfl,rfl⟩
  · intro A hA B hB hne
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hB
    have hdis : Disjoint (O i) (O j) :=
      (explicit_open_edges_eq_or_disjoint (ho i hi) (ho j hj) (hc i hi) (hc j hj)
        (hf i hi) (hf j hj) (hv i hi) (hv j hj)).resolve_left
          (fun h => hne (congrArg closure h))
    have hinter := (explicit_open_edge_closures_eq_or_inter_subset_vertices
      (ho i hi) (ho j hj) (hc i hi) (hc j hj) (hf i hi) (hf j hj)
      (hv i hi) (hv j hj)).resolve_left hne
    rw [hedge i hi,hedge j hj]
    exact ⟨hdis,hinter⟩

/-- Boundary-aware finite deduplication of ACTUAL embedded interval patches.
The open edge is its specified Ioo image, not ambient interior of the closed
Icc carrier. Density, preconnectedness, endpoint frontier and endpoint-only
cross-patch intersections are proved from actual parametrizations. -/
theorem finite_explicit_open_embedded_interval_deduplication
    {K ι : Type*} [TopologicalSpace K] [T2Space K]
    (s : Finset ι) (γ : ι → ℝ → K) (a b : ι → ℝ) (V : Set K)
    (hab : ∀ i ∈ s,a i < b i)
    (hcont : ∀ i ∈ s,ContinuousOn (γ i) (Icc (a i) (b i)))
    (hinj : ∀ i ∈ s,InjOn (γ i) (Icc (a i) (b i)))
    (hopen : ∀ i ∈ s,IsOpen (γ i '' Ioo (a i) (b i)))
    (h0 : ∀ i ∈ s,γ i (a i) ∈ V) (h1 : ∀ i ∈ s,γ i (b i) ∈ V)
    (havoid : ∀ i ∈ s,Disjoint (γ i '' Ioo (a i) (b i)) V) :
    ∃ F : Finset (Set K),F = s.image (fun i => γ i '' Icc (a i) (b i)) ∧
      (⋃ A ∈ F,A) = ⋃ i ∈ s,γ i '' Icc (a i) (b i) ∧
      (∀ A ∈ F,IsCompact A ∧ IsClosed A ∧ IsOpen (A \ V) ∧
        IsPreconnected (A \ V) ∧ closure (A \ V) = A ∧
        Disjoint (A \ V) V ∧ frontier (A \ V) ⊆ V ∧
        ∃ i ∈ s,A = γ i '' Icc (a i) (b i) ∧
          A \ V = γ i '' Ioo (a i) (b i) ∧
          frontier (A \ V) = {γ i (a i),γ i (b i)} ∧
          γ i (a i) ≠ γ i (b i) ∧ γ i (a i) ∈ V ∧ γ i (b i) ∈ V) ∧
      ∀ A ∈ F,∀ B ∈ F,A ≠ B → Disjoint (A \ V) (B \ V) ∧ A ∩ B ⊆ V := by
  classical
  let O := fun i => γ i '' Ioo (a i) (b i)
  have hg (i) (hi : i ∈ s) := explicit_open_embedded_interval_geometry
    (γ i) (hab i hi) (hcont i hi) (hinj i hi) (hopen i hi)
  have hfront (i) (hi : i ∈ s) : frontier (O i) ⊆ V := by
    rw [(hg i hi).2.2.2.2.1]
    intro x hx
    rcases hx with rfl | hx
    · exact h0 i hi
    · exact (mem_singleton_iff.mp hx) ▸ h1 i hi
  obtain ⟨F,hF,hcover,hcert,hpair⟩ := finite_explicit_open_edge_carrier_deduplication
    s O V hopen (fun i hi => (hg i hi).2.2.1) hfront havoid
  have hFi : F = s.image (fun i => γ i '' Icc (a i) (b i)) := by
    rw [hF]
    apply Finset.image_congr
    intro i hi
    exact (hg i hi).2.2.2.1
  have hcover' : (⋃ A ∈ F,A) = ⋃ i ∈ s,γ i '' Icc (a i) (b i) := by
    rw [hcover]
    apply iUnion_congr
    intro i
    apply iUnion_congr
    intro hi
    exact (hg i hi).2.2.2.1
  refine ⟨F,hFi,hcover',?_,hpair⟩
  intro A hA
  obtain ⟨hclosed,hAo,hpre,hdense,hAv,hAf,i,hi,hAi,hOi⟩ := hcert A hA
  have hAi' : A = γ i '' Icc (a i) (b i) := hAi.trans (hg i hi).2.2.2.1
  have hcompact : IsCompact A := hAi'.symm ▸ (hg i hi).1
  refine ⟨hcompact,hclosed,hAo,hpre,hdense,hAv,hAf,i,hi,hAi',hOi,?_,
    (hg i hi).2.2.2.2.2,h0 i hi,h1 i hi⟩
  rw [hOi]
  exact (hg i hi).2.2.2.2.1

end MCWDClassification

