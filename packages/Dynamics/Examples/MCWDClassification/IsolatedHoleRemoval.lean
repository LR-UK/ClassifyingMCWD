module
public import Mathlib.Topology.Connected.Basic

@[expose] public section
open Set
namespace MCWDClassification

/-- Filling each isolated hole in an open separation extends that separation
across the original region. Thus deletion preserves preconnectedness when
each hole has an isolating neighbourhood with preconnected punctured collar.
This formulation allows an infinite family; local finiteness is used only
when constructing the actual isolating collars. -/
theorem isPreconnected_sdiff_isolated_holes
    {X I : Type*} [TopologicalSpace X] (S : Set X) (A N : I → Set X)
    (hS : IsPreconnected S) (hU : IsOpen (S \ ⋃ i, A i))
    (_hAS : ∀ i, A i ⊆ S) (hAN : ∀ i, A i ⊆ N i)
    (hN : ∀ i, IsOpen (N i))
    (hNU : ∀ i, N i \ A i ⊆ S \ ⋃ j, A j)
    (hc : ∀ i, IsPreconnected (N i \ A i))
    (hdis : ∀ i j, i ≠ j → Disjoint (A i) (A j)) :
    IsPreconnected (S \ ⋃ i, A i) := by
  classical
  let U := S \ ⋃ i, A i
  intro P Q hP hQ hcover hUP hUQ
  by_contra hn
  have hno : ∀ z ∈ U, z ∈ P → z ∈ Q → False := by
    intro z hz hp hq
    exact hn ⟨z, hz, hp, hq⟩
  let P0 := U ∩ P
  let Q0 := U ∩ Q
  have hp0 : IsOpen P0 := hU.inter hP
  have hq0 : IsOpen Q0 := hU.inter hQ
  have hcov0 : U ⊆ P0 ∪ Q0 := by
    intro z hz
    rcases hcover hz with hp | hq
    · exact Or.inl ⟨hz, hp⟩
    · exact Or.inr ⟨hz, hq⟩
  have hside : ∀ i, N i \ A i ⊆ P0 ∨ N i \ A i ⊆ Q0 := by
    intro i
    by_cases hp : ((N i \ A i) ∩ P0).Nonempty
    · left
      intro z hz
      rcases hcov0 (hNU i hz) with hzP | hzQ
      · exact hzP
      · obtain ⟨w, hw, hwP, hwQ⟩ := hc i P0 Q0 hp0 hq0
          ((hNU i).trans hcov0) hp ⟨z, hz, hzQ⟩
        exact False.elim (hno w (hNU i hw) hwP.2 hwQ.2)
    · right
      intro z hz
      exact (hcov0 (hNU i hz)).resolve_left (fun hzP => hp ⟨z, hz, hzP⟩)
  let B := {i | N i \ A i ⊆ P0}
  let P' := P0 ∪ ⋃ i ∈ B, N i
  let Q' := Q0 ∪ ⋃ i ∈ Bᶜ, N i
  have hp' : IsOpen P' := hp0.union (isOpen_iUnion fun i => isOpen_iUnion fun _ => hN i)
  have hq' : IsOpen Q' := hq0.union (isOpen_iUnion fun i => isOpen_iUnion fun _ => hN i)
  have hcov' : S ⊆ P' ∪ Q' := by
    intro z hzS
    by_cases hz : z ∈ U
    · rcases hcov0 hz with hp | hq
      · exact Or.inl (Or.inl hp)
      · exact Or.inr (Or.inl hq)
    · have hzA : z ∈ ⋃ i, A i := by
        by_contra h
        exact hz ⟨hzS, h⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hzA
      by_cases hiB : i ∈ B
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hiB, hAN i hi⟩⟩))
      · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hiB, hAN i hi⟩⟩))
  have hpU : ∀ z ∈ U, z ∈ P' → z ∈ P0 := by
    intro z hz hp
    rcases hp with hp | hp
    · exact hp
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hp
      obtain ⟨hiB, hiN⟩ := mem_iUnion.mp hi
      exact hiB ⟨hiN, fun hiA => hz.2 (mem_iUnion.mpr ⟨i, hiA⟩)⟩
  have hqU : ∀ z ∈ U, z ∈ Q' → z ∈ Q0 := by
    intro z hz hq
    rcases hq with hq | hq
    · exact hq
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hq
      obtain ⟨hiB, hiN⟩ := mem_iUnion.mp hi
      have hsideQ := (hside i).resolve_left hiB
      exact hsideQ ⟨hiN, fun hiA => hz.2 (mem_iUnion.mpr ⟨i, hiA⟩)⟩
  have hpout : ∀ z, z ∉ U → z ∈ P' → ∃ i ∈ B, z ∈ A i := by
    intro z hz hp
    rcases hp with hp | hp
    · exact False.elim (hz hp.1)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hp
      obtain ⟨hiB, hiN⟩ := mem_iUnion.mp hi
      refine ⟨i, hiB, ?_⟩
      by_contra hiA
      exact hz (hNU i ⟨hiN, hiA⟩)
  have hqout : ∀ z, z ∉ U → z ∈ Q' → ∃ i ∉ B, z ∈ A i := by
    intro z hz hq
    rcases hq with hq | hq
    · exact False.elim (hz hq.1)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hq
      obtain ⟨hiB, hiN⟩ := mem_iUnion.mp hi
      refine ⟨i, hiB, ?_⟩
      by_contra hiA
      exact hz (hNU i ⟨hiN, hiA⟩)
  obtain ⟨x, hxU, hxP⟩ := hUP
  obtain ⟨y, hyU, hyQ⟩ := hUQ
  obtain ⟨z, _, hzP, hzQ⟩ := hS P' Q' hp' hq' hcov'
    ⟨x, hxU.1, Or.inl ⟨hxU, hxP⟩⟩ ⟨y, hyU.1, Or.inl ⟨hyU, hyQ⟩⟩
  by_cases hzU : z ∈ U
  · exact hno z hzU (hpU z hzU hzP).2 (hqU z hzU hzQ).2
  · obtain ⟨i, hiB, hiA⟩ := hpout z hzU hzP
    obtain ⟨j, hjB, hjA⟩ := hqout z hzU hzQ
    have hij : i = j := by
      by_contra h
      exact disjoint_left.mp (hdis i j h) hiA hjA
    exact hjB (hij ▸ hiB)

end MCWDClassification
