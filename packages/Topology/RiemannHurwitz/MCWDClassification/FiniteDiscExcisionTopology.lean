module
public import MCWDClassification.ClosedDiscCollars
public import MCWDClassification.IsolatedHoleRemoval
public import Mathlib.Topology.Closure

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification

/-- In a finite disjoint closed family, an interior point of the union
is an interior point of its unique member. -/
theorem interior_iUnion_finite_disjoint_closed
    {X I : Type*} [TopologicalSpace X] [Finite I] (A : I → Set X)
    (hA : ∀ i, IsClosed (A i)) (hdis : Pairwise (fun i j => Disjoint (A i) (A j))) :
    interior (⋃ i, A i) = ⋃ i, interior (A i) := by
  classical
  apply Subset.antisymm
  · intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (interior_subset hx)
    let B := ⋃ j : I, ⋃ (_ : j ≠ i), A j
    have hB : IsClosed B := isClosed_iUnion_of_finite
      (fun j => isClosed_iUnion_of_finite (fun _ => hA j))
    let W := interior (⋃ j, A j) \ B
    have hW : IsOpen W := isOpen_interior.sdiff hB
    have hxW : x ∈ W := by
      refine ⟨hx, ?_⟩
      intro hxB
      obtain ⟨j, hji, hxj⟩ := mem_iUnion₂.mp hxB
      exact disjoint_left.mp (hdis hji.symm) hxi hxj
    have hWA : W ⊆ A i := by
      rintro z ⟨hzH, hzB⟩
      obtain ⟨j, hzj⟩ := mem_iUnion.mp (interior_subset hzH)
      by_cases hji : j = i
      · exact hji ▸ hzj
      · exact False.elim (hzB (mem_iUnion₂.mpr ⟨j, hji, hzj⟩))
    exact mem_iUnion.mpr ⟨i, interior_mono hWA (by rw [hW.interior_eq]; exact hxW)⟩
  · intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    exact interior_mono (subset_iUnion A i) hxi

/-- A closed deleted set lying strictly inside an open region affects
its closure precisely by removal of that set's interior. -/
theorem closure_sdiff_closed_subset_open
    {X : Type*} [TopologicalSpace X] {S A : Set X}
    (hS : IsOpen S) (hA : IsClosed A) (hAS : A ⊆ S) :
    closure (S \ A) = closure S \ interior A := by
  apply Subset.antisymm
  · intro x hx
    refine ⟨closure_mono sdiff_subset hx, ?_⟩
    have hcomp : x ∈ closure Aᶜ := closure_mono (fun z hz => hz.2) hx
    simpa only [closure_compl, mem_compl_iff] using hcomp
  · rintro x ⟨hxS, hxA⟩
    by_cases hxin : x ∈ S
    · have hxcomp : x ∈ closure Aᶜ := by
        simpa only [closure_compl, mem_compl_iff] using hxA
      exact hS.inter_closure ⟨hxin, hxcomp⟩
    · have hxout : x ∈ Aᶜ := fun hx => hxin (hAS hx)
      simpa only [sdiff_eq, inter_comm] using hA.isOpen_compl.inter_closure ⟨hxout, hxS⟩

/-- Removing finitely many disjoint closed topological discs contained in
an open connected plane domain leaves an open connected plane domain.
The punctured collars and separation argument are reused from the checked
wandering-domain example construction. -/
theorem isConnected_sdiff_finite_closed_topological_discs
    {I : Type*} [Finite I] {S : Set ℂ} (hS : IsOpen S) (hSc : IsConnected S)
    (A : I → Set ℂ) (hA : ∀ i, IsClosedTopologicalDisc (A i))
    (hAS : ∀ i, A i ⊆ S) (hdis : Pairwise (fun i j => Disjoint (A i) (A j))) :
    IsOpen (S \ ⋃ i, A i) ∧ IsConnected (S \ ⋃ i, A i) := by
  classical
  have hK : IsCompact (⋃ i, A i) := isCompact_iUnion (fun i => (hA i).isCompact)
  have hO : IsOpen (S \ ⋃ i, A i) := hS.sdiff hK.isClosed
  have hcollar (i : I) : ∃ N : Set ℂ, IsOpen N ∧ A i ⊆ N ∧
      N \ A i ⊆ S \ ⋃ j, A j ∧ IsPreconnected (N \ A i) := by
    let B := ⋃ j : I, ⋃ (_ : j ≠ i), A j
    have hB : IsClosed B := isClosed_iUnion_of_finite
      (fun j => isClosed_iUnion_of_finite (fun _ => (hA j).isCompact.isClosed))
    let W := S \ B
    have hW : IsOpen W := hS.sdiff hB
    have hAiW : A i ⊆ W := by
      intro z hz
      refine ⟨hAS i hz, ?_⟩
      intro hzB
      obtain ⟨j, hji, hzj⟩ := mem_iUnion₂.mp hzB
      exact disjoint_left.mp (hdis hji.symm) hz hzj
    obtain ⟨N, hN, hiN, hNW, hNc⟩ := (hA i).exists_collar hW hAiW
    refine ⟨N, hN, hiN, ?_, hNc⟩
    rintro z ⟨hzN, hzi⟩
    refine ⟨(hNW hzN).1, ?_⟩
    intro hzH
    obtain ⟨j, hzj⟩ := mem_iUnion.mp hzH
    by_cases hji : j = i
    · exact hzi (hji ▸ hzj)
    · exact (hNW hzN).2 (mem_iUnion₂.mpr ⟨j, hji, hzj⟩)
  choose N hN hAN hNU hNc using hcollar
  have hpre := isPreconnected_sdiff_isolated_holes S A N hSc.isPreconnected hO
    hAS hAN hN hNU hNc (fun i j hij => hdis hij)
  have hne : (S \ ⋃ i, A i).Nonempty := by
    by_contra hn
    have hSK : S ⊆ ⋃ i, A i := by
      intro z hz
      by_contra hzK
      exact hn ⟨z, hz, hzK⟩
    have heq : S = ⋃ i, A i := hSK.antisymm (iUnion_subset hAS)
    have hSC : IsCompact S := heq.symm ▸ hK
    exact hSC.ne_univ (IsClopen.eq_univ ⟨hSC.isClosed, hS⟩ hSc.nonempty)
  exact ⟨hO, hne, hpre⟩

end MCWDClassification