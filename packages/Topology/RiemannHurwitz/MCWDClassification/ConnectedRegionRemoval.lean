module
public import Mathlib.Topology.Connected.Basic

@[expose] public section
open Set
namespace MCWDClassification

/-- Removing an open region with preconnected frontier preserves
preconnectedness when that frontier is retained in the original set. -/
theorem isPreconnected_sdiff_open_of_frontier
    {X : Type*} [TopologicalSpace X] {S U : Set X}
    (hS : IsPreconnected S) (hU : IsOpen U)
    (hF : IsPreconnected (frontier U)) (hFS : frontier U ⊆ S) :
    IsPreconnected (S \ U) := by
  have hFU : frontier U ⊆ S \ U := by
    intro x hx
    exact ⟨hFS hx, fun hxu => hx.2 (hU.interior_eq.symm ▸ hxu)⟩
  intro A B hA hB hcover hNA hNB
  by_contra hn
  have hab : ∀ x ∈ S \ U, x ∈ A → x ∈ B → False := by
    intro x hx ha hb
    exact hn ⟨x, hx, ha, hb⟩
  have hFC : frontier U ⊆ A ∪ B := hFU.trans hcover
  have hside : frontier U ⊆ A ∨ frontier U ⊆ B := by
    by_cases hfa : (frontier U ∩ A).Nonempty
    · apply Or.inl
      intro x hx
      rcases hFC hx with ha | hb
      · exact ha
      · obtain ⟨y, hy, hyA, hyB⟩ := hF A B hA hB hFC hfa ⟨x, hx, hb⟩
        exact False.elim (hab y (hFU hy) hyA hyB)
    · apply Or.inr
      intro x hx
      exact (hFC hx).resolve_left (fun ha => hfa ⟨x, hx, ha⟩)
  have eliminate : ∀ (A B : Set X), IsOpen A → IsOpen B →
      S \ U ⊆ A ∪ B → (S \ U ∩ A).Nonempty → (S \ U ∩ B).Nonempty →
      (∀ x ∈ S \ U, x ∈ A → x ∈ B → False) → frontier U ⊆ A → False := by
    intro A B hA hB hcover hNA hNB hab hFA
    have hout : ∀ x ∈ S \ U, x ∈ B → x ∉ closure U := by
      intro x hx hb hcl
      have hf : x ∈ frontier U := by
        rw [hU.frontier_eq]
        exact ⟨hcl, hx.2⟩
      exact hab x hx (hFA hf) hb
    have hcov : S ⊆ (A ∪ U) ∪ (B \ closure U) := by
      intro x hx
      by_cases hu : x ∈ U
      · exact Or.inl (Or.inr hu)
      · rcases hcover ⟨hx, hu⟩ with ha | hb
        · exact Or.inl (Or.inl ha)
        · exact Or.inr ⟨hb, hout x ⟨hx, hu⟩ hb⟩
    obtain ⟨a, ha, haA⟩ := hNA
    obtain ⟨b, hb, hbB⟩ := hNB
    obtain ⟨x, hxS, hxA, hxB⟩ := hS (A ∪ U) (B \ closure U)
      (hA.union hU) (hB.sdiff isClosed_closure) hcov
      ⟨a, ha.1, Or.inl haA⟩ ⟨b, hb.1, hbB, hout b hb hbB⟩
    have hxU : x ∉ U := fun hu => hxB.2 (subset_closure hu)
    rcases hxA with ha | hu
    · exact hab x ⟨hxS, hxU⟩ ha hxB.1
    · exact hxU hu
  rcases hside with hFA | hFB
  · exact eliminate A B hA hB hcover hNA hNB hab hFA
  · exact eliminate B A hB hA (by simpa only [union_comm] using hcover)
      hNB hNA (fun x hx hb ha => hab x hx ha hb) hFB


/-- The removal step iterates over a finite family when each frontier
remains outside all the other removed open regions. -/
theorem isPreconnected_sdiff_finite_open_regions
    {X I : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) (U : I → Set X) (s : Finset I)
    (hU : ∀ i ∈ s, IsOpen (U i))
    (hF : ∀ i ∈ s, IsPreconnected (frontier (U i)))
    (hFS : ∀ i ∈ s, frontier (U i) ⊆ S)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (frontier (U i)) (U j)) :
    IsPreconnected (S \ ⋃ i ∈ s, U i) := by
  classical
  revert hU hF hFS hsep
  induction s using Finset.induction_on with
  | empty => intro _ _ _ _; simpa using hS
  | @insert i s hi ih =>
    intro hU hF hFS hsep
    have hm : ∀ j ∈ s, j ∈ insert i s := fun j hj => Finset.mem_insert_of_mem hj
    have hp := ih (fun j hj => hU j (hm j hj)) (fun j hj => hF j (hm j hj))
      (fun j hj => hFS j (hm j hj))
      (fun j hj k hk hne => hsep j (hm j hj) k (hm k hk) hne)
    have hfi : frontier (U i) ⊆ S \ ⋃ j ∈ s, U j := by
      intro x hx
      refine ⟨hFS i (Finset.mem_insert_self i s) hx, ?_⟩
      intro hxin
      obtain ⟨j, hj⟩ := mem_iUnion.mp hxin
      obtain ⟨hjs, hxj⟩ := mem_iUnion.mp hj
      have hne : i ≠ j := fun heq => hi (heq.symm ▸ hjs)
      exact disjoint_left.mp (hsep i (Finset.mem_insert_self i s) j (hm j hjs) hne) hx hxj
    have hp' := isPreconnected_sdiff_open_of_frontier hp
      (hU i (Finset.mem_insert_self i s)) (hF i (Finset.mem_insert_self i s)) hfi
    convert hp' using 1
    ext x
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, mem_sdiff, mem_union]
    tauto

end MCWDClassification
