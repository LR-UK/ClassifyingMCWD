module
public import MCWDClassification.TrimmedPhysicalEdgeAxisNeighborhood
public import MCWDClassification.AnalyticParallelBankVariation
@[expose] public section
noncomputable section
open Set Function Metric MeasureTheory
open scoped Topology ENNReal
namespace MCWDClassification
/-- Actual signed parallel banks of a compact trimmed relative edge lie
INSIDE Omega and OFF the WHOLE physical graph for nonzero offsets. Whole-S
straightening is derived from the finite graph, then the SAME chart is
restricted without changing its functions. Original trim parameters,
signed coordinates and spherical metric/error normalization are retained. -/
theorem trimmed_finite_physical_edge_parallel_bank_placement
    {S Ω : Set ℂ} (hΩ : IsOpen Ω) (V : Finset S) (G : Finset (Set S))
    (A : Set S) (hAG : A ∈ G)
    (hcompact : ∀ B ∈ G,IsCompact B) (hcover : (⋃ B ∈ G,B) = univ)
    (hpair : ∀ B ∈ G,A ≠ B → A ∩ B ⊆ (V : Set S))
    (δ : ℝ → S) {a b u v : ℝ}
    (hclosed : A = δ '' Icc a b) (hopen : A \ (V : Set S) = δ '' Ioo a b)
    (hrel : ∀ t ∈ Ioo a b,(δ t : ℂ) ∈ Ω)
    (e : OpenPartialHomeomorph ℂ ℂ) (hei : AnalyticOnNhd ℂ e.symm e.target)
    {d : ℝ} (hd : d ≠ 0)
    (htarget : ∀ t ∈ Icc a b,(((d*t : ℝ) : ℂ)*Complex.I) ∈ e.target)
    (hparam : ∀ t ∈ Icc a b,(δ t : ℂ) = e.symm (((d*t : ℝ) : ℂ)*Complex.I))
    (hau : a < u) (huv : u ≤ v) (hvb : v < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ W : Set ℂ,IsOpen W ∧ W ⊆ Ω ∩ e.source ∧
      (∀ t ∈ Icc u v,(δ t : ℂ) ∈ W) ∧
      (∀ w ∈ W,w ∈ S ↔ (e w).re = 0) ∧
      Disjoint W ((Subtype.val : S → ℂ) '' (V : Set S)) ∧
      (∀ B ∈ G,B ≠ A → Disjoint W ((Subtype.val : S → ℂ) '' B)) ∧
      ∃ η : ℝ,0 < η ∧
        (∀ h : ℝ,|h| ≤ η → AnalyticOnNhd ℝ (inverseAxisBank e d h) (Icc u v) ∧
          InjOn (inverseAxisBank e d h) (Icc u v) ∧
          (∀ t ∈ Icc u v,inverseAxisBank e d h t ∈ W ∧
            deriv (inverseAxisBank e d h) t ≠ 0 ∧
            e (inverseAxisBank e d h t) = inverseAxisOffsetCoord d h t ∧
            (e (inverseAxisBank e d h t)).re = h ∧
            dist (inverseAxisBank e d h t) (δ t : ℂ) < ε) ∧
          (h ≠ 0 → Disjoint ((inverseAxisBank e d h) '' Icc u v) S) ∧
          eVariationOn (fun t => NoWanderingDomains.stereoEmbed (inverseAxisBank e d h t : OnePoint ℂ))
            (Icc u v) ≤
            (∫⁻ t in Ioo u v,ENNReal.ofReal
              (2*‖deriv (inverseAxisBank e d 0) t‖/(1+‖inverseAxisBank e d 0 t‖^2))) +
                ENNReal.ofReal (ε*(v-u))) ∧
        ∀ h k : ℝ,|h| ≤ η → |k| ≤ η → h ≠ k →
          Disjoint ((inverseAxisBank e d h) '' Icc u v) ((inverseAxisBank e d k) '' Icc u v) := by
  obtain ⟨W₀,hW₀o,hW₀s,hW₀t,hW₀axis,hW₀V,hW₀other⟩ :=
    trimmed_finite_physical_edge_axis_neighbourhood V G A hAG hcompact hcover hpair
      δ hclosed hopen e hd htarget hparam hau hvb
  let W := W₀ ∩ Ω
  have hWo : IsOpen W := hW₀o.inter hΩ
  have htrim (t : ℝ) (ht : t ∈ Icc u v) : t ∈ Ioo a b :=
    ⟨hau.trans_le ht.1,ht.2.trans_lt hvb⟩
  have hWt (t : ℝ) (ht : t ∈ Icc u v) : (δ t : ℂ) ∈ W :=
    ⟨hW₀t t ht,hrel t (htrim t ht)⟩
  have hWs : W ⊆ Ω ∩ e.source := fun _ hw => ⟨hw.2,hW₀s hw.1⟩
  have hWaxis : ∀ w ∈ W,w ∈ S ↔ (e w).re = 0 := fun w hw => hW₀axis w hw.1
  have hzero (t : ℝ) (ht : t ∈ Icc u v) : inverseAxisBank e d 0 t = (δ t : ℂ) := by
    simpa only [inverseAxisBank,inverseAxisOffsetCoord,Complex.ofReal_zero,zero_add]
      using (hparam t (Ioo_subset_Icc_self (htrim t ht))).symm
  let er := e.restrOpen W hWo
  have heiR : AnalyticOnNhd ℂ er.symm er.target := by
    intro z hz
    exact hei z hz.1
  have htR (t : ℝ) (ht : t ∈ Icc u v) : inverseAxisOffsetCoord d 0 t ∈ er.target := by
    change inverseAxisOffsetCoord d 0 t ∈ e.target ∩ e.symm ⁻¹' W
    constructor
    · simpa only [inverseAxisOffsetCoord,Complex.ofReal_zero,zero_add] using
        htarget t (Ioo_subset_Icc_self (htrim t ht))
    · change inverseAxisBank e d 0 t ∈ W
      rw [hzero t ht]
      exact hWt t ht
  obtain ⟨η₀,hη₀,K,_,hKt,hcoord⟩ := inverse_axis_compact_offset_tube er d u v htR
  obtain ⟨η₁,hη₁,hbanks,hdis⟩ := inverse_axis_parallel_banks_variation_control er heiR hd huv htR hε
  let η := min η₀ η₁
  have hη : 0 < η := lt_min hη₀ hη₁
  refine ⟨W,hWo,hWs,hWt,hWaxis,hW₀V.mono_left inter_subset_left,
    (fun B hB hBA => (hW₀other B hB hBA).mono_left inter_subset_left),η,hη,?_,?_⟩
  · intro h hh
    have hh₀ : |h| ≤ η₀ := hh.trans (min_le_left _ _)
    have hh₁ : |h| ≤ η₁ := hh.trans (min_le_right _ _)
    obtain ⟨ha,hi,hdata,hvar⟩ := hbanks h hh₁
    refine ⟨ha,hi,?_,?_,hvar⟩
    · intro t ht
      have hdata' : inverseAxisBank e d h t ∈ er.source ∧
          deriv (inverseAxisBank e d h) t ≠ 0 ∧
          (e (inverseAxisBank e d h t)).re = h ∧
          dist (inverseAxisBank e d h t) (inverseAxisBank e d 0 t) < ε := hdata t ht
      have hfull : e (inverseAxisBank e d h t) = inverseAxisOffsetCoord d h t :=
        er.right_inv (hKt (hcoord h hh₀ t ht))
      refine ⟨hdata'.1.2,hdata'.2.1,hfull,hdata'.2.2.1,?_⟩
      rw [← hzero t ht]
      exact hdata'.2.2.2
    · intro hne
      apply disjoint_left.mpr
      rintro z ⟨t,ht,rfl⟩ hzS
      have hdata' : inverseAxisBank e d h t ∈ er.source ∧
          deriv (inverseAxisBank e d h) t ≠ 0 ∧
          (e (inverseAxisBank e d h t)).re = h ∧
          dist (inverseAxisBank e d h t) (inverseAxisBank e d 0 t) < ε := hdata t ht
      exact hne (hdata'.2.2.1.symm.trans ((hWaxis _ hdata'.1.2).mp hzS))
  · intro h k hh hk hne
    exact hdis h k (hh.trans (min_le_right _ _)) (hk.trans (min_le_right _ _)) hne
end MCWDClassification
