module
public import MCWDClassification.AssignedOriginalArcVariation
public import MCWDClassification.FiniteClosedPieceArcAssignment
public import MCWDClassification.EmbeddedArcSubdivisionMetricVariation
@[expose] public section
noncomputable section
open Set Function
open scoped BigOperators ENNReal
namespace MCWDClassification
set_option maxHeartbeats 1500000

/-- Finite physical seams DERIVE the subdivision of a whole disjoint
embedded-arc family and its aggregate variation budget. Exact original
variation is partitioned first; each used original reference is then
charged once, regardless of the number of assigned subarcs. -/
theorem finite_reference_family_original_variation
    {ι κ X Y : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [TopologicalSpace X] [T2Space X] [PseudoEMetricSpace Y]
    (γ : ι → ℝ → X) (a b : ι → ℝ)
    (hγc : ∀ i,ContinuousOn (γ i) (Icc (a i) (b i)))
    (hγi : ∀ i,InjOn (γ i) (Icc (a i) (b i)))
    (V : Set X) (hV : V.Finite)
    (hpair : ∀ i j,i ≠ j → (γ i '' Icc (a i) (b i)) ∩ (γ j '' Icc (a j) (b j)) ⊆ V)
    (ψ : κ → ℝ → X) (hψc : ∀ j,ContinuousOn (ψ j) (Icc 0 1))
    (hψi : ∀ j,InjOn (ψ j) (Icc 0 1))
    (hcover : ∀ j,ψ j '' Icc 0 1 ⊆ ⋃ i,γ i '' Icc (a i) (b i))
    (hψdis : Pairwise (Disjoint on fun j => ψ j '' Ioo 0 1)) (F : X → Y) :
    ∃ (E : κ → Finset (ℝ × ℝ)) (piece : (j : κ) → E j → ι),
      (∀ j,∀ q ∈ E j,0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ 1) ∧
      (∀ j,∀ q : E j,ψ j '' Icc q.val.1 q.val.2 ⊆
        γ (piece j q) '' Icc (a (piece j q)) (b (piece j q))) ∧
      (∀ j,(⋃ q ∈ E j,ψ j '' Icc q.1 q.2) = ψ j '' Icc 0 1) ∧
      Pairwise (Disjoint on fun q : (Σ j,E j) => ψ q.1 '' Ioo q.2.val.1 q.2.val.2) ∧
      (∑ j,eVariationOn (F ∘ ψ j) (Icc 0 1)) ≤
        ∑ i ∈ Finset.univ.image (fun q : (Σ j,E j) => piece q.1 q.2),
          eVariationOn (F ∘ γ i) (Icc (a i) (b i)) := by
  classical
  let P := fun i => γ i '' Icc (a i) (b i)
  have hPc (i : ι) : IsClosed (P i) := (isCompact_Icc.image_of_continuousOn (hγc i)).isClosed
  choose E piece hE hass hclosed _hopen hdis using fun j =>
    finite_embedded_arc_closed_piece_assignment P hPc V hV hpair (ψ j) (hψc j) (hψi j) (hcover j)
  have hbounds (j : κ) (q) (hq : q ∈ E j) : 0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ 1 :=
    ⟨(hE j q hq).1,(hE j q hq).2.1,(hE j q hq).2.2.1⟩
  have hsub (j : κ) (q : E j) : Icc q.val.1 q.val.2 ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (hbounds j q q.property).1 (hbounds j q q.property).2.2
  have hdisjoint : Pairwise (Disjoint on fun q : (Σ j,E j) => ψ q.1 '' Ioo q.2.val.1 q.2.val.2) := by
    rintro ⟨i,p⟩ ⟨j,q⟩ hne
    by_cases hij : i = j
    · subst j
      apply hdis i p p.property q q.property
      intro hpq
      apply hne
      exact congrArg (Sigma.mk i) (Subtype.ext hpq)
    · apply (hψdis hij).mono
      · apply image_mono
        exact Ioo_subset_Ioo (hbounds i p p.property).1 (hbounds i p p.property).2.2
      · apply image_mono
        exact Ioo_subset_Ioo (hbounds j q q.property).1 (hbounds j q q.property).2.2
  have hcharge := assigned_embedded_subarcs_variation_le_used_originals γ a b
    (fun q : (Σ j,E j) => ψ q.1) (fun q => q.2.val.1) (fun q => q.2.val.2)
    (fun q => piece q.1 q.2) F hγc hγi
    (fun q => (hbounds q.1 q.2 q.2.property).2.1)
    (fun q => (hψc q.1).mono (hsub q.1 q.2))
    (fun q => (hψi q.1).mono (hsub q.1 q.2))
    (fun q => hass q.1 q.2) hdisjoint
  refine ⟨E,piece,hbounds,hass,hclosed,hdisjoint,?_⟩
  have hmetric (j : κ) :
      (∑ q : E j,eVariationOn (F ∘ ψ j) (Icc q.val.1 q.val.2)) =
        eVariationOn (F ∘ ψ j) (Icc 0 1) :=
    (Finset.sum_coe_sort (E j) (fun q => eVariationOn (F ∘ ψ j) (Icc q.1 q.2))).trans
      (embedded_arc_subdivision_metric_variation (ψ j) F (hψi j) (E j) (hbounds j) (hclosed j) (hdis j))
  calc
    (∑ j,eVariationOn (F ∘ ψ j) (Icc 0 1)) =
        ∑ j,∑ q : E j,eVariationOn (F ∘ ψ j) (Icc q.val.1 q.val.2) := by
      apply Finset.sum_congr rfl
      intro j _
      exact (hmetric j).symm
    _ = ∑ q : (Σ j,E j),eVariationOn (F ∘ ψ q.1) (Icc q.2.val.1 q.2.val.2) :=
      (Fintype.sum_sigma (fun q : (Σ j,E j) => eVariationOn (F ∘ ψ q.1) (Icc q.2.val.1 q.2.val.2))).symm
    _ ≤ _ := hcharge
end MCWDClassification
