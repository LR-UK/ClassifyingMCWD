module
public import MCWDClassification.AnalyticAxisParallelBanks
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
@[expose] public section
noncomputable section
open Set Function Metric
open scoped Topology
namespace MCWDClassification
/-- A compact trimmed ORIGINAL physical edge has a whole-S axis chart
neighbourhood in its SAME retained e/d coordinates. All other closed edges
and the common vertices are genuinely excluded using compactness; no
whole-S straightening property of the original edge chart is assumed. -/
theorem trimmed_finite_physical_edge_axis_neighbourhood
    {S : Set ℂ} (V : Finset S) (G : Finset (Set S)) (A : Set S) (_hAG : A ∈ G)
    (hcompact : ∀ B ∈ G,IsCompact B) (hcover : (⋃ B ∈ G,B) = univ)
    (hpair : ∀ B ∈ G,A ≠ B → A ∩ B ⊆ (V : Set S))
    (δ : ℝ → S) {a b u v : ℝ}
    (hclosed : A = δ '' Icc a b) (hopen : A \ (V : Set S) = δ '' Ioo a b)
    (e : OpenPartialHomeomorph ℂ ℂ) {d : ℝ} (hd : d ≠ 0)
    (htarget : ∀ t ∈ Icc a b,(((d*t : ℝ) : ℂ)*Complex.I) ∈ e.target)
    (hparam : ∀ t ∈ Icc a b,(δ t : ℂ) = e.symm (((d*t : ℝ) : ℂ)*Complex.I))
    (hau : a < u) (hvb : v < b) :
    ∃ W : Set ℂ,IsOpen W ∧ W ⊆ e.source ∧
      (∀ t ∈ Icc u v,(δ t : ℂ) ∈ W) ∧
      (∀ w ∈ W,w ∈ S ↔ (e w).re = 0) ∧
      Disjoint W ((Subtype.val : S → ℂ) '' (V : Set S)) ∧
      ∀ B ∈ G,B ≠ A → Disjoint W ((Subtype.val : S → ℂ) '' B) := by
  classical
  let O := ⋃ B : ↥(G.erase A),(Subtype.val : S → ℂ) '' B.val
  let D := O ∪ (Subtype.val : S → ℂ) '' (V : Set S)
  have hOc : IsCompact O := isCompact_iUnion (fun B : ↥(G.erase A) =>
    (hcompact B.val (Finset.mem_of_mem_erase B.property)).image continuous_subtype_val)
  have hDc : IsCompact D := hOc.union (V.finite_toSet.image (Subtype.val : S → ℂ)).isCompact
  let H : ℂ → ℝ := fun w => (e w).im / d
  have hH : ContinuousOn H e.source :=
    (Complex.continuous_im.comp_continuousOn e.continuousOn).div_const d
  let W := (e.source ∩ H ⁻¹' Ioo a b) \ D
  have hWo : IsOpen W := (hH.isOpen_inter_preimage e.open_source isOpen_Ioo).sdiff hDc.isClosed
  have htrim (t : ℝ) (ht : t ∈ Icc u v) : t ∈ Ioo a b :=
    ⟨hau.trans_le ht.1,ht.2.trans_lt hvb⟩
  have hnotD (t : ℝ) (ht : t ∈ Icc u v) : (δ t : ℂ) ∉ D := by
    have hp : δ t ∈ A \ (V : Set S) := by
      rw [hopen]
      exact ⟨t,htrim t ht,rfl⟩
    intro hh
    rcases hh with hh | hh
    · obtain ⟨B,q,hq,hqt⟩ := mem_iUnion.mp hh
      have hqt' : q = δ t := Subtype.ext hqt
      have hB := Finset.mem_erase.mp B.property
      exact hp.2 (hpair B.val hB.2 hB.1.symm ⟨hp.1,hqt' ▸ hq⟩)
    · obtain ⟨q,hq,hqt⟩ := hh
      exact hp.2 ((show q = δ t from Subtype.ext hqt) ▸ hq)
  have hWt (t : ℝ) (ht : t ∈ Icc u v) : (δ t : ℂ) ∈ W := by
    have htI := Ioo_subset_Icc_self (htrim t ht)
    have hs : (δ t : ℂ) ∈ e.source := hparam t htI ▸ e.map_target (htarget t htI)
    have hc : e (δ t : ℂ) = (((d*t : ℝ) : ℂ)*Complex.I) := by
      rw [hparam t htI,e.right_inv (htarget t htI)]
    have hHt : H (δ t : ℂ) = t := by simp [H,hc,hd]
    refine ⟨⟨hs,?_⟩,hnotD t ht⟩
    change H (δ t : ℂ) ∈ Ioo a b
    rw [hHt]
    exact htrim t ht
  refine ⟨W,hWo,(fun _ hw => hw.1.1),hWt,?_,?_,?_⟩
  · intro w hw
    constructor
    · intro hwS
      let p : S := ⟨w,hwS⟩
      have hpcover : p ∈ ⋃ B ∈ G,B := hcover.symm ▸ mem_univ p
      obtain ⟨B,hBG,hpB⟩ := mem_iUnion₂.mp hpcover
      have hBA : B = A := by
        by_contra hne
        exact hw.2 (Or.inl (mem_iUnion.mpr ⟨⟨B,Finset.mem_erase.mpr ⟨hne,hBG⟩⟩,p,hpB,rfl⟩))
      have hpA : p ∈ A := hBA ▸ hpB
      rw [hclosed] at hpA
      obtain ⟨t,ht,hδp⟩ := hpA
      have hwδ : w = (δ t : ℂ) := (congrArg Subtype.val hδp).symm
      rw [hwδ,hparam t ht,e.right_inv (htarget t ht)]
      simp
    · intro hre
      let t := H w
      have ht : t ∈ Ioo a b := hw.1.2
      have hdt : d*t = (e w).im := by
        dsimp only [t,H]
        field_simp [hd]
      have hc : e w = (((d*t : ℝ) : ℂ)*Complex.I) := by
        apply Complex.ext <;> simp [hre,hdt]
      have hδw : (δ t : ℂ) = w := by
        rw [hparam t (Ioo_subset_Icc_self ht),← hc,e.left_inv hw.1.1]
      exact hδw ▸ (δ t).property
  · apply disjoint_left.mpr
    exact fun _ hw hv => hw.2 (Or.inr hv)
  · intro B hBG hBA
    apply disjoint_left.mpr
    intro w hw hB
    exact hw.2 (Or.inl (mem_iUnion.mpr ⟨⟨B,Finset.mem_erase.mpr ⟨hBA,hBG⟩⟩,hB⟩))
end MCWDClassification
