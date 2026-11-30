module
public import MCWDClassification.ActualAxisClosedStrips
@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification

theorem embedded_closed_edge_endpoints_mem_vertices
    {X : Type*} (δ : ℝ → X) {A V : Set X} {a b : ℝ} (hab : a < b)
    (hi : InjOn δ (Icc a b)) (hclosed : A = δ '' Icc a b)
    (hopen : A \ V = δ '' Ioo a b) : δ a ∈ V ∧ δ b ∈ V := by
  have haA : δ a ∈ A := hclosed.symm ▸ ⟨a,left_mem_Icc.mpr hab.le,rfl⟩
  have hbA : δ b ∈ A := hclosed.symm ▸ ⟨b,right_mem_Icc.mpr hab.le,rfl⟩
  constructor
  · by_contra hn
    have hh : δ a ∈ δ '' Ioo a b := hopen ▸ ⟨haA,hn⟩
    obtain ⟨t,ht,heq⟩ := hh
    have hta := hi (Ioo_subset_Icc_self ht) (left_mem_Icc.mpr hab.le) heq
    exact ht.1.ne hta.symm
  · by_contra hn
    have hh : δ b ∈ δ '' Ioo a b := hopen ▸ ⟨hbA,hn⟩
    obtain ⟨t,ht,heq⟩ := hh
    have htb := hi (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr hab.le) heq
    exact ht.2.ne htb

/-- The endpoints of every selected relative edge belong to the DERIVED
frontier-vertex filter. Original inverse-axis injectivity and continuity
supply the endpoint and closed-carrier facts; no endpoint premise occurs. -/
theorem actual_selected_axis_edge_endpoints
    {S Ω W : Set ℂ} (V : Finset S) (G H : Finset (Set S)) (_hHG : H ⊆ G)
    (δ : G → ℝ → S) (e : G → OpenPartialHomeomorph ℂ ℂ)
    (_hei : ∀ i,AnalyticOnNhd ℂ (e i).symm (e i).target)
    (d a b : G → ℝ) (hd : ∀ i,d i ≠ 0) (hab : ∀ i,a i < b i)
    (htarget : ∀ i,∀ t ∈ Icc (a i) (b i),(((d i*t : ℝ) : ℂ)*Complex.I) ∈ (e i).target)
    (hparam : ∀ i,∀ t ∈ Icc (a i) (b i),(δ i t : ℂ) = (e i).symm (((d i*t : ℝ) : ℂ)*Complex.I))
    (hclosed : ∀ i : G,(i : Set S) = δ i '' Icc (a i) (b i))
    (hopen : ∀ i : G,(i : Set S) \ (V : Set S) = δ i '' Ioo (a i) (b i))
    (hselected : (frontier W ∩ Ω) \ ((Subtype.val : S → ℂ) '' (V : Set S)) =
      ⋃ A ∈ H,(Subtype.val : S → ℂ) '' (A \ (V : Set S))) :
    ∀ i : G,(i : Set S) ∈ H →
      inverseAxisBank (e i) (d i) 0 (a i) ∈ ((Subtype.val : S → ℂ) '' (V : Set S)) ∩ frontier W ∧
      inverseAxisBank (e i) (d i) 0 (b i) ∈ ((Subtype.val : S → ℂ) '' (V : Set S)) ∩ frontier W := by
  intro i hiH
  have hp (t : ℝ) (ht : t ∈ Icc (a i) (b i)) :
      inverseAxisBank (e i) (d i) 0 t = (δ i t : ℂ) := by
    symm
    simpa only [inverseAxisBank,inverseAxisOffsetCoord,Complex.ofReal_zero,zero_add] using hparam i t ht
  have ht : ∀ k : ℝ,|k| ≤ 0 → ∀ t ∈ Icc (a i) (b i),inverseAxisOffsetCoord (d i) k t ∈ (e i).target := by
    intro k hk t htt
    have hk0 : k = 0 := abs_eq_zero.mp (le_antisymm hk (abs_nonneg _))
    subst k
    simpa only [inverseAxisOffsetCoord,Complex.ofReal_zero,zero_add] using htarget i t htt
  obtain ⟨hbc,hbi,_⟩ := (inverse_axis_offset_bank_geometry (e i) (hd i) ht).1 0 (by simp)
  have hδi : InjOn (δ i) (Icc (a i) (b i)) := by
    intro t htt u huu heq
    apply hbi htt huu
    rw [hp t htt,hp u huu,heq]
  have hends := embedded_closed_edge_endpoints_mem_vertices (δ i) (hab i) hδi (hclosed i) (hopen i)
  have hfront : inverseAxisBank (e i) (d i) 0 '' Ioo (a i) (b i) ⊆ frontier W := by
    rintro z ⟨t,htt,rfl⟩
    have hδ : δ i t ∈ (i : Set S) \ (V : Set S) := hopen i |>.symm ▸ ⟨t,htt,rfl⟩
    have hz : (δ i t : ℂ) ∈ (frontier W ∩ Ω) \ ((Subtype.val : S → ℂ) '' (V : Set S)) := by
      rw [hselected]
      exact mem_iUnion₂.mpr ⟨i,hiH,δ i t,hδ,rfl⟩
    rw [hp t (Ioo_subset_Icc_self htt)]
    exact hz.1.1
  have hbc' : ContinuousOn (inverseAxisBank (e i) (d i) 0) (closure (Ioo (a i) (b i))) := by
    rwa [closure_Ioo (hab i).ne]
  have hfull : inverseAxisBank (e i) (d i) 0 '' Icc (a i) (b i) ⊆ frontier W := by
    have hh := hbc'.image_closure
    rw [closure_Ioo (hab i).ne] at hh
    exact hh.trans (closure_minimal hfront isClosed_frontier)
  refine ⟨⟨?_,hfull ⟨a i,left_mem_Icc.mpr (hab i).le,rfl⟩⟩,
    ⟨?_,hfull ⟨b i,right_mem_Icc.mpr (hab i).le,rfl⟩⟩⟩
  · exact ⟨δ i (a i),hends.1,(hp (a i) (left_mem_Icc.mpr (hab i).le)).symm⟩
  · exact ⟨δ i (b i),hends.2,(hp (b i) (right_mem_Icc.mpr (hab i).le)).symm⟩
end MCWDClassification
