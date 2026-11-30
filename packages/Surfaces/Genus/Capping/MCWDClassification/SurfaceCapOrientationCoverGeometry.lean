module
public import MCWDClassification.SurfaceWholeCapCharts
public import MCWDClassification.SurfaceFiniteCompactSeparation

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Metric Topology Function
namespace MCWDClassification

/-- Construct the actual open cover needed to glue local orientations:
the original open cap complement and pairwise disjoint cap patches.
Each cap patch lies in one complex-coordinate chart and its overlap
with the original open interior is preconnected. -/
theorem exists_charted_cap_cover_with_preconnected_interior_overlaps
    {S I : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [Finite I]
    (A : I → Set S)
    (hcap : ∀ i, ∃ e : closedBall (0 : ℂ) 1 → S,
      IsClosedEmbedding e ∧ range e = A i ∧ HasPrescribedDiskLocalExtensions e)
    (hdis : Pairwise fun i j => Disjoint (A i) (A j)) :
    let U := (⋃ i, A i)ᶜ
    IsOpen U ∧ ∃ N : I → Set S,
      (∀ i, IsOpen (N i)) ∧ (∀ i, A i ⊆ N i) ∧
      (Pairwise fun i j => Disjoint (N i) (N j)) ∧
      (∀ i, ∃ q : OpenPartialHomeomorph S ℂ,
        N i ⊆ q.source ∧ IsPreconnected (N i ∩ U)) ∧
      U ∪ (⋃ i, N i) = univ := by
  classical
  let U := (⋃ i, A i)ᶜ
  let : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  choose e he hr hlocal using hcap
  have hA : ∀ i, IsCompact (A i) := by
    intro i
    rw [← hr i]
    exact isCompact_range (he i).continuous
  have hU : IsOpen U := (isClosed_iUnion_of_finite fun i => (hA i).isClosed).isOpen_compl
  obtain ⟨W,hW,hAW,hWd⟩ :=
    exists_pairwise_disjoint_open_neighborhoods_of_compact_family A hA hdis
  have hpatch : ∀ i, ∃ N : Set S, IsOpen N ∧ A i ⊆ N ∧ N ⊆ W i ∧
      ∃ q : OpenPartialHomeomorph S ℂ, N ⊆ q.source ∧ IsPreconnected (N ∩ U) := by
    intro i
    obtain ⟨q,heq,hqW,hdisc⟩ :=
      exists_whole_cap_chart_of_prescribed_local_extensions
        (e i) (he i).continuous (he i).injective (hlocal i) (hW i)
        (by rw [hr i]; exact hAW i)
    have hAq : A i ⊆ q.source := by rwa [hr i] at heq
    have hdisc' : IsClosedTopologicalDisc (q '' A i) := by rwa [hr i] at hdisc
    obtain ⟨N,hN,hAN,hNq,hNc⟩ :=
      exists_collar_of_closedDisc_in_open_chart (A i) q hAq hdisc'
        q.source q.open_source hAq
    have hNW : N ⊆ W i := hNq.trans hqW
    have heq : N ∩ U = N \ A i := by
      ext x
      constructor
      · rintro ⟨hxN,hxU⟩
        exact ⟨hxN,fun hxi => hxU (mem_iUnion.mpr ⟨i,hxi⟩)⟩
      · rintro ⟨hxN,hxi⟩
        refine ⟨hxN,?_⟩
        intro hxA
        obtain ⟨j,hxj⟩ := mem_iUnion.mp hxA
        by_cases hji : j = i
        · exact hxi (hji ▸ hxj)
        · exact disjoint_left.mp (hWd (Ne.symm hji)) (hNW hxN) (hAW j hxj)
    refine ⟨N,hN,hAN,hNW,q,hNq,?_⟩
    rwa [heq]
  choose N hN hAN hNW q hNq hNc using hpatch
  refine ⟨hU,N,hN,hAN,?_,fun i => ⟨q i,hNq i,hNc i⟩,?_⟩
  · intro i j hij
    exact (hWd hij).mono (hNW i) (hNW j)
  · apply eq_univ_iff_forall.mpr
    intro x
    by_cases hx : x ∈ U
    · exact Or.inl hx
    · right
      have hxA : x ∈ ⋃ i, A i := not_not.mp hx
      obtain ⟨i,hxi⟩ := mem_iUnion.mp hxA
      exact mem_iUnion.mpr ⟨i,hAN i hxi⟩

end MCWDClassification
#print axioms MCWDClassification.exists_charted_cap_cover_with_preconnected_interior_overlaps
