module
public import MCWDClassification.ActualFiniteLayerBankAggregation
public import MCWDClassification.ActualNativeInnerRelativeCurveBudget
public import MCWDClassification.ActualSelectedAxisEndpoints
public import MCWDClassification.ActualInnerCurveFamily
@[expose] public section
noncomputable section
open Set Function Metric MeasureTheory
open scoped ENNReal BigOperators
namespace MCWDClassification
set_option maxHeartbeats 3000000

/-- ONE finite-layer metric factory on the SAME original physical profile.
Actual curve budgets, occupied signs, common wider rectangles, source bank
aggregation and fixed circle error are all derived. Any smaller common
width works, and the actual relative curves may be chosen AFTER that width. -/
theorem actual_finite_layer_relative_curve_metric_factory
    {S Ω : Set ℂ} (hΩ : IsOpen Ω) (V : Finset S) (G F : Finset (Set S)) (hFG : F ⊆ G)
    (hcompact : ∀ B ∈ G,IsCompact B) (hcover : (⋃ B ∈ G,B) = univ)
    (hpair : ∀ B ∈ G,∀ C ∈ G,B ≠ C →
      Disjoint (B \ (V : Set S)) (C \ (V : Set S)) ∧ B ∩ C ⊆ (V : Set S))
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
    (M : ℕ) (hWo : ∀ k : Fin M,IsOpen (W k.val)) (hWΩ : ∀ k : Fin M,W k.val ⊆ Ω)
    (hselected : ∀ k : Fin M,(frontier (W k.val) ∩ Ω) \ ((Subtype.val : S → ℂ) '' (V : Set S)) =
      ⋃ B ∈ H (k.val+1),(Subtype.val : S → ℂ) '' (B \ (V : Set S)))
    (Z : Fin M → Finset ℂ)
    (hZ : ∀ k,(Z k : Set ℂ) = ((Subtype.val : S → ℂ) '' (V : Set S)) ∩ frontier (W k.val)) :
    let edge := fun (k : Fin M) (j : H (k.val+1)) => (⟨j.val,hFG (hHF (k.val+1) j.property)⟩ : G)
    ∀ ε : ℝ,0 < ε → ∃ R : ℝ,0 < R ∧ ∀ ρ ∈ Ioo 0 R,∃ η : ℝ,0 < η ∧
      ∀ h ∈ Ioc 0 η,
      let K := fun k : Fin M => selectedAxisObstacle (Z k)
        ((fun i => (frame i).axis) ∘ edge k) ((fun i => (frame i).scale) ∘ edge k)
        ((fun i => (frame i).lower) ∘ edge k) ((fun i => (frame i).upper) ∘ edge k) ρ h
      (∀ k,closure (W k.val \ K k) ∩ Ω ⊆ W k.val) →
      ∀ data : ∀ k : Fin M,ActualInnerCurveFamily Ω (W k.val \ K k),
      letI : ∀ k,Fintype (data k).index := fun k => (data k).finiteIndex
      (∑ k : Fin M,∑ i,eVariationOn (fun t => NoWanderingDomains.stereoEmbed
        (((data k).curve i).trace t : OnePoint ℂ)) univ) ≤
        P+(M : ℝ≥0∞)*ENNReal.ofReal ε+
          ∑ k : Fin M,∑ (_p : Z k),∑ (_s : Bool),ENNReal.ofReal (4*Real.pi*ρ) := by
  classical
  let edge := fun (k : Fin M) (j : H (k.val+1)) => (⟨j.val,hFG (hHF (k.val+1) j.property)⟩ : G)
  let δ := fun i : G => (frame i).param
  let e := fun i : G => (frame i).axis
  let d := fun i : G => (frame i).scale
  let a := fun i : G => (frame i).lower
  let b := fun i : G => (frame i).upper
  have hparam (i : G) (t : ℝ) (ht : t ∈ Icc (a i) (b i)) :
      (δ i t : ℂ) = (e i).symm ((((d i)*t : ℝ) : ℂ)*Complex.I) :=
    ((hFrame i).ambient_param t ht).symm.trans ((hFrame i).ambient_axis t)
  have hzero (i : G) (t : ℝ) (ht : t ∈ Icc (a i) (b i)) :
      (δ i t : ℂ) = inverseAxisBank (e i) (d i) 0 t := by
    simpa only [inverseAxisBank,inverseAxisOffsetCoord,Complex.ofReal_zero,zero_add] using hparam i t ht
  have hEdgeInjective (k : Fin M) : Injective (edge k) := by
    intro i j hij
    exact Subtype.ext (congrArg (fun g : G => g.val) hij)
  have hrel (k : Fin M) (j : H (k.val+1)) (t : ℝ) (ht : t ∈ Ioo (a (edge k j)) (b (edge k j))) :
      (δ (edge k j) t : ℂ) ∈ Ω := by
    apply hFrel j.val (hHF (k.val+1) j.property)
    rw [(hFrame (edge k j)).open_carrier]
    exact ⟨t,ht,rfl⟩
  have hZsub (k : Fin M) : (Z k : Set ℂ) ⊆ (Subtype.val : S → ℂ) '' (V : Set S) :=
    (hZ k) ▸ inter_subset_left
  have hends (k : Fin M) (j : H (k.val+1)) :
      (δ (edge k j) (a (edge k j)) : ℂ) ∈ Z k ∧ (δ (edge k j) (b (edge k j)) : ℂ) ∈ Z k := by
    have he := actual_selected_axis_edge_endpoints V G (H (k.val+1))
      (fun B hB => hFG (hHF (k.val+1) hB)) δ e (fun i => (hFrame i).inverse_analytic) d a b
      (fun i => (hFrame i).scale_ne) (fun i => (hFrame i).lower_lt_upper)
      (fun i => (hFrame i).axis_target) hparam (fun i => (hFrame i).closed_carrier)
      (fun i => (hFrame i).open_carrier) (hselected k) (edge k j) j.property
    change _ ∈ (Z k : Set ℂ) ∧ _ ∈ (Z k : Set ℂ)
    rw [hZ k,hzero _ _ (left_mem_Icc.mpr (hFrame _).lower_lt_upper.le),
      hzero _ _ (right_mem_Icc.mpr (hFrame _).lower_lt_upper.le)]
    exact he
  dsimp only
  intro ε hε
  have hper (k : Fin M) := actual_native_inner_relative_curve_original_budget hΩ V G hcompact hcover hpair
    δ e (fun i => (hFrame i).inverse_analytic) d a b (fun i => (hFrame i).scale_ne)
    (fun i => (hFrame i).lower_lt_upper) (fun i => (hFrame i).param_continuous)
    (fun i => (hFrame i).axis_target) hparam (fun i => (hFrame i).closed_carrier)
    (fun i => (hFrame i).open_carrier) (edge k) (hEdgeInjective k) (hrel k) (Z k) (hZsub k) (hends k) hε
  choose Rk hRk hfactory using hper
  obtain ⟨R,hR,hRle⟩ := finite_positive_family_common_lower_bound Rk hRk
  refine ⟨R,hR,?_⟩
  intro ρ hρ
  choose ηk u v hηk htrim hrect hdata using fun k => hfactory k ρ ⟨hρ.1,hρ.2.trans_le (hRle k)⟩
  let un : ℕ → G → ℝ := fun k i => if hk : k < M then u ⟨k,hk⟩ i else (a i+b i)/2
  let vn : ℕ → G → ℝ := fun k i => if hk : k < M then v ⟨k,hk⟩ i else (a i+b i)/2
  have htrimNat (k : ℕ) (hk : k ∈ Finset.range M) (i : G) :
      (frame i).lower < un k i ∧ un k i ≤ vn k i ∧ vn k i < (frame i).upper := by
    simpa only [un,vn,dite_eq_left (Finset.mem_range.mp hk)] using htrim ⟨k,Finset.mem_range.mp hk⟩ i
  obtain ⟨U,T,ηb,hηb,_hUT,_hcontain,_hrectB,haggregate⟩ :=
    actual_finite_layer_original_bank_aggregation hΩ V G F hFG hcompact hcover
      (fun B hB C hC hne => (hpair B hB C hC hne).2) frame hFrame hFrel H hHF W L hL P hbudget M un vn htrimNat
  obtain ⟨ηg,hηg,hηgle⟩ := finite_positive_family_common_lower_bound ηk hηk
  refine ⟨min ηb ηg,lt_min hηb hηg,?_⟩
  intro h hh hcl data
  let : ∀ k,Fintype (data k).index := fun k => (data k).finiteIndex
  have hsmall (k : Fin M) : h ∈ Ioc 0 (ηk k) :=
    ⟨hh.1,hh.2.trans ((min_le_right _ _).trans (hηgle k))⟩
  have hcurves (k : Fin M) := hdata k h (hsmall k) (W k.val) (hWo k) (hWΩ k) (hcl k)
    (data k).index (data k).carrier (data k).curve (data k).witness (data k).disjoint
    (fun i y hy => (data k).cover ▸ mem_iUnion.mpr ⟨i,hy⟩)
  choose O hO hbound using hcurves
  let On : (k : ℕ) → Finset (H (k+1) × Bool) := fun k => if hk : k < M then O ⟨k,hk⟩ else ∅
  have hOn : ∀ k ∈ Finset.range M,∀ z ∈ On k,∃ t ∈ Icc
      (un k ⟨z.1.val,hFG (hHF (k+1) z.1.property)⟩) (vn k ⟨z.1.val,hFG (hHF (k+1) z.1.property)⟩),
      inverseAxisBank (frame ⟨z.1.val,hFG (hHF (k+1) z.1.property)⟩).axis
        (frame ⟨z.1.val,hFG (hHF (k+1) z.1.property)⟩).scale (if z.2 then h else -h) t ∈ W k := by
    intro k hk z hz
    have hkM := Finset.mem_range.mp hk
    simp only [On,dite_eq_left hkM] at hz
    simpa only [un,vn,dite_eq_left hkM] using hO ⟨k,hkM⟩ z hz
  have hagg := haggregate (fun _ => h) (fun k _ => ⟨hh.1,hh.2.trans (min_le_left _ _)⟩) On hOn
  let charge := fun (k : ℕ) (z : H (k+1) × Bool) =>
    ∫⁻ t in Ioo (frame ⟨z.1.val,hFG (hHF (k+1) z.1.property)⟩).lower
      (frame ⟨z.1.val,hFG (hHF (k+1) z.1.property)⟩).upper,
      ENNReal.ofReal (2*‖deriv (inverseAxisBank (frame ⟨z.1.val,hFG (hHF (k+1) z.1.property)⟩).axis
        (frame ⟨z.1.val,hFG (hHF (k+1) z.1.property)⟩).scale 0) t‖ /
        (1+‖inverseAxisBank (frame ⟨z.1.val,hFG (hHF (k+1) z.1.property)⟩).axis
          (frame ⟨z.1.val,hFG (hHF (k+1) z.1.property)⟩).scale 0 t‖^2))
  have haggFin : (∑ k : Fin M,∑ z ∈ O k,charge k.val z) ≤ P := by
    have heq : (∑ k : Fin M,∑ z ∈ O k,charge k.val z) = ∑ k ∈ Finset.range M,∑ z ∈ On k,charge k z := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro k _
      simp only [On,dite_eq_left k.isLt]
    rw [heq]
    exact hagg
  calc
    _ ≤ ∑ k : Fin M,((∑ z ∈ O k,charge k.val z)+ENNReal.ofReal ε+
        ∑ (_p : Z k),∑ (_s : Bool),ENNReal.ofReal (4*Real.pi*ρ)) :=
      Finset.sum_le_sum (fun k _ => hbound k)
    _ = (∑ k : Fin M,∑ z ∈ O k,charge k.val z)+(M : ℝ≥0∞)*ENNReal.ofReal ε+
        ∑ k : Fin M,∑ (_p : Z k),∑ (_s : Bool),ENNReal.ofReal (4*Real.pi*ρ) := by
      simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ ≤ _ := add_le_add (add_le_add haggFin le_rfl) le_rfl
end MCWDClassification
