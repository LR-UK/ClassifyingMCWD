module
public import MCWDClassification.ActualFiniteLayerCommonRectangles
@[expose] public section
noncomputable section
open Set Function Metric MeasureTheory
open scoped ENNReal BigOperators
namespace MCWDClassification
set_option maxHeartbeats 1500000

/-- Assemble the EXISTING native arbitrary-cutoff source budget on the
SAME frame. Different layer rectangles are genuinely enlarged and a new
common off-S rectangle is derived. Selected edge/sign labels map injectively
into measured labels; actual occupied samples and literal zero-bank lengths
are transported before the checked source callback is invoked. -/
theorem actual_finite_layer_original_bank_aggregation
    {S Ω : Set ℂ} (hΩ : IsOpen Ω) (V : Finset S) (G F : Finset (Set S)) (hFG : F ⊆ G)
    (hcompact : ∀ B ∈ G,IsCompact B) (hcover : (⋃ B ∈ G,B) = univ)
    (hpair : ∀ B ∈ G,∀ C ∈ G,B ≠ C → B ∩ C ⊆ (V : Set S))
    (frame : G → PhysicalAxisFrame S) (hFrame : ∀ i,(frame i).Certifies i.val V)
    (hFrel : ∀ B ∈ F,B \ (V : Set S) ⊆ (Subtype.val : S → ℂ) ⁻¹' Ω)
    (H : ℕ → Finset (Set S)) (hHF : ∀ k,H k ⊆ F) (W : ℕ → Set ℂ)
    (L : F → ℝ) (hL : ∀ j,ENNReal.ofReal (L j) = (frame ⟨j.val,hFG j.property⟩).length)
    (P : ℝ≥0∞)
    (hbudget : ∀ U T : G → ℝ,
      (∀ i,(frame i).lower < U i ∧ U i ≤ T i ∧ T i < (frame i).upper) →
      ∀ η : ℝ,0 < η →
      (∀ j : F,∀ h : ℝ,|h| ≤ η → ∀ t ∈ Icc (U ⟨j.val,hFG j.property⟩) (T ⟨j.val,hFG j.property⟩),
        inverseAxisOffsetCoord (frame ⟨j.val,hFG j.property⟩).scale h t ∈ (frame ⟨j.val,hFG j.property⟩).axis.target) →
      (∀ j : F,∀ h : ℝ,0 < |h| → |h| ≤ η → ∀ t ∈ Icc (U ⟨j.val,hFG j.property⟩) (T ⟨j.val,hFG j.property⟩),
        inverseAxisBank (frame ⟨j.val,hFG j.property⟩).axis (frame ⟨j.val,hFG j.property⟩).scale h t ∉ S) →
      ∀ M : ℕ,∀ O : ℕ → Finset (F × Bool),
        (∀ k ∈ Finset.range M,∀ z ∈ O k,∃ h t : ℝ,
          0 < h ∧ h ≤ η ∧ t ∈ Icc (U ⟨z.1.val,hFG z.1.property⟩) (T ⟨z.1.val,hFG z.1.property⟩) ∧
          inverseAxisBank (frame ⟨z.1.val,hFG z.1.property⟩).axis (frame ⟨z.1.val,hFG z.1.property⟩).scale
            (if z.2 then h else -h) t ∈ W k) →
        (∑ k ∈ Finset.range M,∑ z ∈ (O k).filter (fun z => z.1.val ∈ H (k+1)),ENNReal.ofReal (L z.1)) ≤ P)
    (M : ℕ) (u v : ℕ → G → ℝ)
    (htrim : ∀ k ∈ Finset.range M,∀ i,(frame i).lower < u k i ∧
      u k i ≤ v k i ∧ v k i < (frame i).upper) :
    let edge := fun (k : ℕ) (j : H (k+1)) => (⟨j.val,hFG (hHF (k+1) j.property)⟩ : G)
    ∃ (U T : G → ℝ) (η : ℝ),0 < η ∧
      (∀ i,(frame i).lower < U i ∧ U i ≤ T i ∧ T i < (frame i).upper) ∧
      (∀ k ∈ Finset.range M,∀ i,U i ≤ u k i ∧ v k i ≤ T i) ∧
      (∀ j : F,∀ h : ℝ,|h| ≤ η → ∀ t ∈ Icc (U ⟨j.val,hFG j.property⟩) (T ⟨j.val,hFG j.property⟩),
        inverseAxisOffsetCoord (frame ⟨j.val,hFG j.property⟩).scale h t ∈ (frame ⟨j.val,hFG j.property⟩).axis.target ∧
        inverseAxisBank (frame ⟨j.val,hFG j.property⟩).axis (frame ⟨j.val,hFG j.property⟩).scale h t ∈ Ω ∧
        (h ≠ 0 → inverseAxisBank (frame ⟨j.val,hFG j.property⟩).axis (frame ⟨j.val,hFG j.property⟩).scale h t ∉ S)) ∧
      ∀ h : ℕ → ℝ,(∀ k ∈ Finset.range M,0 < h k ∧ h k ≤ η) →
      ∀ O : (k : ℕ) → Finset (H (k+1) × Bool),
        (∀ k ∈ Finset.range M,∀ z ∈ O k,∃ t ∈ Icc (u k (edge k z.1)) (v k (edge k z.1)),
          inverseAxisBank (frame (edge k z.1)).axis (frame (edge k z.1)).scale (if z.2 then h k else -(h k)) t ∈ W k) →
        (∑ k ∈ Finset.range M,∑ z ∈ O k,
          ∫⁻ t in Ioo (frame (edge k z.1)).lower (frame (edge k z.1)).upper,
            ENNReal.ofReal (2*‖deriv (inverseAxisBank (frame (edge k z.1)).axis (frame (edge k z.1)).scale 0) t‖ /
              (1+‖inverseAxisBank (frame (edge k z.1)).axis (frame (edge k z.1)).scale 0 t‖^2))) ≤ P := by
  classical
  let inc : F → G := fun j => ⟨j.val,hFG j.property⟩
  let edge := fun (k : ℕ) (j : H (k+1)) => (⟨j.val,hFG (hHF (k+1) j.property)⟩ : G)
  obtain ⟨U,T,η,hη,hbr,hcontains,hrect⟩ := actual_finite_layer_common_bank_rectangles
    hΩ V G F hFG hcompact hcover hpair frame hFrame hFrel M u v htrim
  refine ⟨U,T,η,hη,hbr,hcontains,hrect,?_⟩
  intro h hh O hocc
  let lift := fun (k : ℕ) (z : H (k+1) × Bool) => ((⟨z.1.val,hHF (k+1) z.1.property⟩ : F),z.2)
  have hlift (k : ℕ) : Injective (lift k) := by
    intro z w heq
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg (fun q : F × Bool => q.1.val) heq
    · exact congrArg (fun q : F × Bool => q.2) heq
  let Q : ℕ → Finset (F × Bool) := fun k => (O k).image (lift k)
  have hQselected (k : ℕ) : (Q k).filter (fun z => z.1.val ∈ H (k+1)) = Q k := by
    apply Finset.filter_eq_self.mpr
    intro z hz
    obtain ⟨w,_hw,rfl⟩ := Finset.mem_image.mp hz
    exact w.1.property
  have hQocc : ∀ k ∈ Finset.range M,∀ z ∈ Q k,∃ s t : ℝ,
      0 < s ∧ s ≤ η ∧ t ∈ Icc (U (inc z.1)) (T (inc z.1)) ∧
      inverseAxisBank (frame (inc z.1)).axis (frame (inc z.1)).scale (if z.2 then s else -s) t ∈ W k := by
    intro k hk z hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨t,ht,hwt⟩ := hocc k hk w hw
    exact ⟨h k,t,(hh k hk).1,(hh k hk).2,
      ⟨(hcontains k hk (edge k w.1)).1.trans ht.1,ht.2.trans (hcontains k hk (edge k w.1)).2⟩,hwt⟩
  have hb := hbudget U T hbr η hη
    (fun j s hs t ht => (hrect j s hs t ht).1)
    (fun j s hs hsη t ht => (hrect j s hsη t ht).2.2 (abs_pos.mp hs)) M Q hQocc
  simp_rw [hQselected] at hb
  have hsum (k : ℕ) :
      (∑ z ∈ O k,∫⁻ t in Ioo (frame (edge k z.1)).lower (frame (edge k z.1)).upper,
        ENNReal.ofReal (2*‖deriv (inverseAxisBank (frame (edge k z.1)).axis (frame (edge k z.1)).scale 0) t‖ /
          (1+‖inverseAxisBank (frame (edge k z.1)).axis (frame (edge k z.1)).scale 0 t‖^2))) =
      ∑ z ∈ Q k,ENNReal.ofReal (L z.1) := by
    dsimp only [Q]
    rw [Finset.sum_image (fun z _ w _ heq => hlift k heq)]
    apply Finset.sum_congr rfl
    intro z _hz
    have he := (hL (lift k z).1).trans ((frame (inc (lift k z).1)).length_eq_zero_bank (hFrame _))
    exact he.symm
  have heq := Finset.sum_congr rfl (fun k (_hk : k ∈ Finset.range M) => hsum k)
  exact heq.symm ▸ hb
end MCWDClassification
