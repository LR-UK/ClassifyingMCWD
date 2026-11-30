module
public import MCWDClassification.EmbeddedArcOriginalVariation
public import MCWDClassification.FiniteOriginalSubarcVariation
@[expose] public section
noncomputable section
open Set Function
open scoped BigOperators ENNReal
namespace MCWDClassification
/-- A finite family of actual embedded subarcs of one ORIGINAL embedded
bank/circle arc, with disjoint physical open carriers, has total metric
variation bounded by that original arc. Original parameters, orientation,
parameter-interval disjointness and the aggregate inequality are DERIVED.
The metric observation F can be the unchanged spherical embedding. -/
theorem finite_embedded_subarcs_variation_le_original
    {ι X Y : Type*} [Fintype ι] [TopologicalSpace X] [T2Space X] [PseudoEMetricSpace Y]
    (γ : ℝ → X) (δ : ι → ℝ → X) (F : X → Y) {a b : ℝ} (u v : ι → ℝ)
    (hγc : ContinuousOn γ (Icc a b)) (hγi : InjOn γ (Icc a b))
    (huv : ∀ i,u i < v i)
    (hδc : ∀ i,ContinuousOn (δ i) (Icc (u i) (v i)))
    (hδi : ∀ i,InjOn (δ i) (Icc (u i) (v i)))
    (hsub : ∀ i,δ i '' Icc (u i) (v i) ⊆ γ '' Icc a b)
    (hdis : Pairwise (Disjoint on fun i => δ i '' Ioo (u i) (v i))) :
    (∑ i,eVariationOn (F ∘ δ i) (Icc (u i) (v i))) ≤ eVariationOn (F ∘ γ) (Icc a b) := by
  classical
  choose φ hc hi hm hmatch hmono hvar _hbound using fun i =>
    embedded_subarc_original_parameter_variation γ (δ i) F (huv i).le hγc hγi (hδc i) (hδi i) (hsub i)
  let l := fun i => min (φ i (u i)) (φ i (v i))
  let r := fun i => max (φ i (u i)) (φ i (v i))
  have himages (i : ι) : φ i '' Icc (u i) (v i) = Icc (l i) (r i) ∧
      φ i '' Ioo (u i) (v i) = Ioo (l i) (r i) ∧ l i < r i := by
    have hu : u i ∈ Icc (u i) (v i) := left_mem_Icc.mpr (huv i).le
    have hv : v i ∈ Icc (u i) (v i) := right_mem_Icc.mpr (huv i).le
    rcases hmono i with h | h
    · have hlt := h hu hv (huv i)
      simp only [l,r,min_eq_left hlt.le,max_eq_right hlt.le]
      exact ⟨ContinuousOn.image_Icc_of_monotoneOn (huv i).le (hc i) h.monotoneOn,
        ContinuousOn.image_Ioo_of_strictMonoOn (huv i).le (hc i) h,hlt⟩
    · have hlt := h hu hv (huv i)
      simp only [l,r,min_eq_right hlt.le,max_eq_left hlt.le]
      exact ⟨ContinuousOn.image_Icc_of_antitoneOn (huv i).le (hc i) h.antitoneOn,
        ContinuousOn.image_Ioo_of_strictAntiOn (huv i).le (hc i) h,hlt⟩
  have hphysical (i : ι) : δ i '' Ioo (u i) (v i) = γ '' Ioo (l i) (r i) := by
    rw [← (himages i).2.1,image_image]
    exact image_congr (fun t ht => hmatch i t (Ioo_subset_Icc_self ht))
  have hint (i : ι) : Icc (l i) (r i) ⊆ Icc a b := by
    rw [← (himages i).1]
    exact image_subset_iff.mpr (hm i)
  have hinterval : Pairwise (Disjoint on fun i => Ioo (l i) (r i)) := by
    intro i j hij
    apply disjoint_left.mpr
    intro t hti htj
    have hd : Disjoint (δ i '' Ioo (u i) (v i)) (δ j '' Ioo (u j) (v j)) := hdis hij
    rw [hphysical i,hphysical j] at hd
    exact disjoint_left.mp hd ⟨t,hti,rfl⟩ ⟨t,htj,rfl⟩
  let q := fun i : ι => (l i,r i)
  have hqi : Injective q := by
    intro i j heq
    by_contra hij
    obtain ⟨t,ht1,ht2⟩ := exists_between (himages i).2.2
    have hl : l i = l j := congrArg Prod.fst heq
    have hr : r i = r j := congrArg Prod.snd heq
    exact disjoint_left.mp (hinterval hij) ⟨ht1,ht2⟩ ⟨hl ▸ ht1,hr ▸ ht2⟩
  let Q := Finset.univ.image q
  have hQpos : ∀ p ∈ Q,p.1 < p.2 := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact (himages i).2.2
  have hQsub : ∀ p ∈ Q,Icc p.1 p.2 ⊆ Icc a b := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact hint i
  have hQdis : ∀ p ∈ Q,∀ t ∈ Q,p ≠ t → Disjoint (Ioo p.1 p.2) (Ioo t.1 t.2) := by
    intro p hp t ht hne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht
    exact hinterval (fun hij => hne (congrArg q hij))
  calc
    (∑ i,eVariationOn (F ∘ δ i) (Icc (u i) (v i))) =
        ∑ i,eVariationOn (F ∘ γ) (Icc (l i) (r i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hvar i,(himages i).1]
    _ = ∑ p ∈ Q,eVariationOn (F ∘ γ) (Icc p.1 p.2) := by
      dsimp only [Q]
      rw [Finset.sum_image (fun i _ j _ hij => hqi hij)]
    _ ≤ eVariationOn (F ∘ γ) (Icc a b) :=
      finite_open_disjoint_subinterval_variation_le (F ∘ γ) Q hQpos hQsub hQdis
end MCWDClassification
