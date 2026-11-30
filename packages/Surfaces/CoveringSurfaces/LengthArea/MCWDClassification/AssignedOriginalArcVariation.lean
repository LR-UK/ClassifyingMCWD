module
public import MCWDClassification.FiniteEmbeddedSubarcVariation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
@[expose] public section
noncomputable section
open Set Function
open scoped BigOperators ENNReal
namespace MCWDClassification

/-- Charge actual disjoint embedded subarcs to their original labelled
references. All subarcs assigned to the SAME bank or semicircle are summed
before applying its original variation bound, so subdivision creates no
extra multiplicity. -/
theorem assigned_embedded_subarcs_variation_le_original_sum
    {ι κ X Y : Type*} [Fintype ι] [Fintype κ]
    [TopologicalSpace X] [T2Space X] [PseudoEMetricSpace Y]
    (γ : ι → ℝ → X) (a b : ι → ℝ) (δ : κ → ℝ → X) (u v : κ → ℝ)
    (piece : κ → ι) (F : X → Y)
    (hγc : ∀ i,ContinuousOn (γ i) (Icc (a i) (b i)))
    (hγi : ∀ i,InjOn (γ i) (Icc (a i) (b i)))
    (huv : ∀ j,u j < v j)
    (hδc : ∀ j,ContinuousOn (δ j) (Icc (u j) (v j)))
    (hδi : ∀ j,InjOn (δ j) (Icc (u j) (v j)))
    (hsub : ∀ j,δ j '' Icc (u j) (v j) ⊆ γ (piece j) '' Icc (a (piece j)) (b (piece j)))
    (hdis : Pairwise (Disjoint on fun j => δ j '' Ioo (u j) (v j))) :
    (∑ j,eVariationOn (F ∘ δ j) (Icc (u j) (v j))) ≤
      ∑ i,eVariationOn (F ∘ γ i) (Icc (a i) (b i)) := by
  classical
  rw [← Fintype.sum_fiberwise piece]
  apply Finset.sum_le_sum
  intro i _
  apply finite_embedded_subarcs_variation_le_original (γ i)
    (fun j : {j // piece j = i} => δ j.val) F
    (fun j => u j.val) (fun j => v j.val) (hγc i) (hγi i)
    (fun j => huv j.val) (fun j => hδc j.val) (fun j => hδi j.val)
  · intro j
    simpa only [j.property] using hsub j.val
  · intro j k hjk
    exact hdis (fun heq => hjk (Subtype.ext heq))
/-- Only references actually used by a subarc are charged. In particular,
an unoccupied signed bank never enters the original-source length sum. -/
theorem assigned_embedded_subarcs_variation_le_used_originals
    {ι κ X Y : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [TopologicalSpace X] [T2Space X] [PseudoEMetricSpace Y]
    (γ : ι → ℝ → X) (a b : ι → ℝ) (δ : κ → ℝ → X) (u v : κ → ℝ)
    (piece : κ → ι) (F : X → Y)
    (hγc : ∀ i,ContinuousOn (γ i) (Icc (a i) (b i)))
    (hγi : ∀ i,InjOn (γ i) (Icc (a i) (b i)))
    (huv : ∀ j,u j < v j)
    (hδc : ∀ j,ContinuousOn (δ j) (Icc (u j) (v j)))
    (hδi : ∀ j,InjOn (δ j) (Icc (u j) (v j)))
    (hsub : ∀ j,δ j '' Icc (u j) (v j) ⊆ γ (piece j) '' Icc (a (piece j)) (b (piece j)))
    (hdis : Pairwise (Disjoint on fun j => δ j '' Ioo (u j) (v j))) :
    let J := Finset.univ.image piece
    (∑ j,eVariationOn (F ∘ δ j) (Icc (u j) (v j))) ≤
      ∑ i ∈ J,eVariationOn (F ∘ γ i) (Icc (a i) (b i)) := by
  classical
  let J := Finset.univ.image piece
  let p : κ → J := fun j => ⟨piece j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩
  have hh := assigned_embedded_subarcs_variation_le_original_sum
    (fun i : J => γ i.val) (fun i => a i.val) (fun i => b i.val) δ u v p F
    (fun i => hγc i.val) (fun i => hγi i.val) huv hδc hδi hsub hdis
  exact hh.trans_eq (Finset.sum_coe_sort J (fun i => eVariationOn (F ∘ γ i) (Icc (a i) (b i))))
end MCWDClassification
