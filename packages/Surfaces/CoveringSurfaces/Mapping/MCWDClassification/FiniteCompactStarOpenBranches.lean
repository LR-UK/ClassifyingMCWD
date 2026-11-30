module
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic
@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification

/-- A finite compact star derives openness of each shorter punctured branch
in its ACTUAL carrier. The open window is covered by the full branches;
compact other branches, the selected tail and the hub are removed. No open
edge or carrier manifold hypothesis is supplied. -/
theorem finite_compact_star_punctured_branch_isOpen
    {X ι : Type*} [TopologicalSpace X] [T2Space X] [Fintype ι]
    (S : Set X) (γ : ι → ℝ → X) (p : X)
    (hc : ∀ i,ContinuousOn (γ i) (Icc 0 1))
    (hi : ∀ i,InjOn (γ i) (Icc 0 1))
    (hzero : ∀ i,γ i 0 = p)
    (hpair : ∀ i j,i ≠ j →
      (γ i '' Icc 0 1) ∩ (γ j '' Icc 0 1) ⊆ {p})
    (N : Set X) (hN : IsOpen N)
    (hcover : S ∩ N ⊆ ⋃ j,γ j '' Icc 0 1)
    (i : ι) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hsmall : γ i '' Ioo 0 s ⊆ N) :
    IsOpen ((Subtype.val : S → X) ⁻¹' (γ i '' Ioo 0 s)) := by
  classical
  let others : Set X := ⋃ j : {j : ι // j ≠ i},γ j.val '' Icc 0 1
  have hothers : IsClosed others := by
    exact isClosed_iUnion_of_finite (fun j =>
      (isCompact_Icc.image_of_continuousOn (hc j.val)).isClosed)
  have htail : IsClosed (γ i '' Icc s 1) :=
    (isCompact_Icc.image_of_continuousOn ((hc i).mono (Icc_subset_Icc hs.le le_rfl))).isClosed
  let bad : Set X := {p} ∪ (γ i '' Icc s 1) ∪ others
  have hbad : IsClosed bad := (isClosed_singleton.union htail).union hothers
  have heq : (Subtype.val : S → X) ⁻¹' (γ i '' Ioo 0 s) =
      (Subtype.val : S → X) ⁻¹' (N \ bad) := by
    ext x
    constructor
    · intro hx
      obtain ⟨t,ht,hxt⟩ := hx
      have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le,ht.2.le.trans hs1⟩
      have hxp : (x : X) ≠ p := by
        intro he
        have heq := (hi i) htI (left_mem_Icc.mpr zero_le_one)
          (hxt.trans (he.trans (hzero i).symm))
        exact (ne_of_gt ht.1) heq
      refine ⟨hsmall ⟨t,ht,hxt⟩,?_⟩
      rintro ((hp | htailmem) | hother)
      · exact hxp hp
      · obtain ⟨u,hu,hux⟩ := htailmem
        have hut := (hi i) ⟨hs.le.trans hu.1,hu.2⟩ htI (hux.trans hxt.symm)
        exact (not_lt_of_ge (hut ▸ hu.1)) ht.2
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hother
        have hp := hpair j.val i j.property ⟨hj,⟨t,htI,hxt⟩⟩
        exact hxp hp
    · rintro ⟨hxN,hnot⟩
      obtain ⟨j,t,ht,hxt⟩ := mem_iUnion.mp (hcover ⟨x.property,hxN⟩)
      by_cases hji : j = i
      · subst j
        refine ⟨t,⟨?_,?_⟩,hxt⟩
        · by_contra h
          have ht0 : t = 0 := le_antisymm (le_of_not_gt h) ht.1
          apply hnot
          exact Or.inl (Or.inl (by simpa only [mem_singleton_iff,ht0,hzero] using hxt.symm))
        · by_contra h
          exact hnot (Or.inl (Or.inr ⟨t,⟨le_of_not_gt h,ht.2⟩,hxt⟩))
      · exact False.elim (hnot (Or.inr (mem_iUnion.mpr ⟨⟨j,hji⟩,t,ht,hxt⟩)))
  rw [heq]
  exact (hN.sdiff hbad).preimage continuous_subtype_val
end MCWDClassification
