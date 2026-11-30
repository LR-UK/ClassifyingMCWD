module
public import MCWDClassification.FiniteCompactBankSeparation
public import MCWDClassification.FiniteBankVariationBudget
public import MCWDClassification.TrimmedPhysicalEdgeBankPlacement
public import MCWDClassification.AnalyticSphericalSpeedFinite
@[expose] public section
noncomputable section
open Set Function Metric MeasureTheory
open scoped Topology ENNReal
namespace MCWDClassification
/-- A finite family of actual original trims has ONE common signed-offset
size and genuinely PAIRWISE DISJOINT banks for every edge/sign label.
Compact separation derives different-edge disjointness; original chart
coordinates derive same-edge sign disjointness. Individual metric budgets
also derive an arbitrarily small UNIFORM total error for any selected
subset of bank labels, not from C0 proximity alone. -/
theorem finite_actual_trimmed_signed_bank_family
    {ι : Type*} [Fintype ι] {S Ω : Set ℂ} (hΩ : IsOpen Ω)
    (V : Finset S) (G : Finset (Set S))
    (hcompact : ∀ B ∈ G,IsCompact B) (hcover : (⋃ B ∈ G,B) = univ)
    (hpair : ∀ B ∈ G,∀ C ∈ G,B ≠ C →
      Disjoint (B \ (V : Set S)) (C \ (V : Set S)) ∧ B ∩ C ⊆ (V : Set S))
    (A : ι → Set S) (hAG : ∀ i,A i ∈ G) (hAi : Injective A)
    (δ : ι → ℝ → S) (a b u v : ι → ℝ)
    (hδc : ∀ i,ContinuousOn (δ i) (Icc (a i) (b i)))
    (hclosed : ∀ i,A i = δ i '' Icc (a i) (b i))
    (hopen : ∀ i,A i \ (V : Set S) = δ i '' Ioo (a i) (b i))
    (hrel : ∀ i,∀ t ∈ Ioo (a i) (b i),(δ i t : ℂ) ∈ Ω)
    (e : ι → OpenPartialHomeomorph ℂ ℂ)
    (hei : ∀ i,AnalyticOnNhd ℂ (e i).symm (e i).target)
    (d : ι → ℝ) (hd : ∀ i,d i ≠ 0)
    (htarget : ∀ i,∀ t ∈ Icc (a i) (b i),(((d i*t : ℝ) : ℂ)*Complex.I) ∈ (e i).target)
    (hparam : ∀ i,∀ t ∈ Icc (a i) (b i),(δ i t : ℂ) = (e i).symm (((d i*t : ℝ) : ℂ)*Complex.I))
    (hau : ∀ i,a i < u i) (huv : ∀ i,u i ≤ v i) (hvb : ∀ i,v i < b i)
    {ε : ℝ} (hε : 0 < ε) :
    let Λ := fun i => ∫⁻ t in Ioo (u i) (v i),ENNReal.ofReal
      (2*‖deriv (inverseAxisBank (e i) (d i) 0) t‖/(1+‖inverseAxisBank (e i) (d i) 0 t‖^2))
    (∀ i,Λ i < ∞) ∧
    ∃ τ : ℝ,0 < τ ∧ τ ≤ ε ∧ τ*(∑ z : ι × Bool,(v z.1-u z.1)) ≤ ε ∧
    ∃ W : ι → Set ℂ,
      (∀ i,IsOpen (W i) ∧ W i ⊆ Ω ∩ (e i).source ∧
        (∀ t ∈ Icc (u i) (v i),(δ i t : ℂ) ∈ W i) ∧
        (∀ w ∈ W i,w ∈ S ↔ (e i w).re = 0) ∧
        Disjoint (W i) ((Subtype.val : S → ℂ) '' (V : Set S)) ∧
        ∀ B ∈ G,B ≠ A i → Disjoint (W i) ((Subtype.val : S → ℂ) '' B)) ∧
    ∃ η : ℝ,0 < η ∧ ∀ h : ℝ,0 < h → h ≤ η →
      let γ := fun z : ι × Bool => inverseAxisBank (e z.1) (d z.1) (if z.2 then h else -h)
      (∀ z : ι × Bool,AnalyticOnNhd ℝ (γ z) (Icc (u z.1) (v z.1)) ∧
        InjOn (γ z) (Icc (u z.1) (v z.1)) ∧
        (∀ t ∈ Icc (u z.1) (v z.1),γ z t ∈ W z.1 ∧ deriv (γ z) t ≠ 0 ∧
          e z.1 (γ z t) = inverseAxisOffsetCoord (d z.1) (if z.2 then h else -h) t ∧
          (e z.1 (γ z t)).re = (if z.2 then h else -h) ∧ dist (γ z t) (δ z.1 t : ℂ) < τ) ∧
        Disjoint (γ z '' Icc (u z.1) (v z.1)) S ∧
        eVariationOn (fun t => NoWanderingDomains.stereoEmbed (γ z t : OnePoint ℂ))
          (Icc (u z.1) (v z.1)) < ∞ ∧
        eVariationOn (fun t => NoWanderingDomains.stereoEmbed (γ z t : OnePoint ℂ))
          (Icc (u z.1) (v z.1)) ≤ Λ z.1+ENNReal.ofReal (τ*(v z.1-u z.1))) ∧
      Pairwise (Disjoint on fun z : ι × Bool => γ z '' Icc (u z.1) (v z.1)) ∧
      ∀ J : Finset (ι × Bool),
        (∑ z ∈ J,eVariationOn (fun t => NoWanderingDomains.stereoEmbed (γ z t : OnePoint ℂ))
          (Icc (u z.1) (v z.1))) ≤ (∑ z ∈ J,Λ z.1)+ENNReal.ofReal ε := by
  classical
  let Λ := fun i => ∫⁻ t in Ioo (u i) (v i),ENNReal.ofReal
    (2*‖deriv (inverseAxisBank (e i) (d i) 0) t‖/(1+‖inverseAxisBank (e i) (d i) 0 t‖^2))
  have htrim (i : ι) (t : ℝ) (ht : t ∈ Icc (u i) (v i)) : t ∈ Ioo (a i) (b i) :=
    ⟨(hau i).trans_le ht.1,ht.2.trans_lt (hvb i)⟩
  have hzeroTarget (i : ι) (t : ℝ) (ht : t ∈ Icc (u i) (v i)) :
      inverseAxisOffsetCoord (d i) 0 t ∈ (e i).target := by
    simpa only [inverseAxisOffsetCoord,Complex.ofReal_zero,zero_add] using
      htarget i t (Ioo_subset_Icc_self (htrim i t ht))
  have hΛ (i : ι) : Λ i < ∞ :=
    analytic_spherical_speed_integral_lt_top (huv i)
      (fun t ht => (inverse_axis_offset_bank_regular (e i) (hei i) (hd i) (hzeroTarget i t ht)).1)
  let K := fun i => (fun t => (δ i t : ℂ)) '' Icc (u i) (v i)
  have hK (i : ι) : IsCompact (K i) := isCompact_Icc.image_of_continuousOn
    ((continuous_subtype_val.comp_continuousOn (hδc i)).mono
      (Icc_subset_Icc (hau i).le (hvb i).le))
  have hOpen (i : ι) (t : ℝ) (ht : t ∈ Icc (u i) (v i)) :
      δ i t ∈ A i \ (V : Set S) := by
    rw [hopen i]
    exact ⟨t,htrim i t ht,rfl⟩
  have hKd : Pairwise (Disjoint on K) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro x ⟨t,ht,rfl⟩ ⟨s,hs,hst⟩
    have heq : δ j s = δ i t := Subtype.ext hst
    exact disjoint_left.mp (hpair (A i) (hAG i) (A j) (hAG j) (hAi.ne hij)).1
      (hOpen i t ht) (heq ▸ hOpen j s hs)
  obtain ⟨ρ,hρ,hρdis⟩ := finite_compact_family_uniform_disjoint_thickenings K hK hKd
  let total := ∑ z : ι × Bool,(v z.1-u z.1)
  have htotal : 0 ≤ total := Finset.sum_nonneg (fun z _ => sub_nonneg.mpr (huv z.1))
  let τ := min ρ (ε/(total+1))
  have hτ : 0 < τ := lt_min hρ (div_pos hε (by linarith))
  have hτρ : τ ≤ ρ := min_le_left _ _
  have hbudget₁ : τ*(total+1) ≤ ε :=
    (le_div_iff₀ (show 0 < total+1 by linarith)).mp (min_le_right _ _)
  have hτε : τ ≤ ε := by nlinarith [mul_nonneg hτ.le htotal]
  have hbudget : τ*total ≤ ε := by nlinarith
  have hper (i : ι) := trimmed_finite_physical_edge_parallel_bank_placement hΩ V G (A i) (hAG i)
    hcompact hcover (fun B hB hAB => (hpair (A i) (hAG i) B hB hAB).2)
    (δ i) (hclosed i) (hopen i) (hrel i) (e i) (hei i) (hd i) (htarget i) (hparam i)
    (hau i) (huv i) (hvb i) hτ
  choose W hWo hWs hWt hWax hWV hWother ηi hηi hbanks hSame using hper
  obtain ⟨η,hη,hle⟩ := finite_positive_family_common_lower_bound ηi hηi
  refine ⟨hΛ,τ,hτ,hτε,hbudget,W,?_,η,hη,?_⟩
  · exact fun i => ⟨hWo i,hWs i,hWt i,hWax i,hWV i,hWother i⟩
  · intro h hh hηh
    let γ := fun z : ι × Bool => inverseAxisBank (e z.1) (d z.1) (if z.2 then h else -h)
    have hbound (i : ι) (s : Bool) : |(if s then h else -h : ℝ)| ≤ ηi i := by
      cases s
      · change |-h| ≤ ηi i
        simpa only [abs_neg,abs_of_pos hh] using hηh.trans (hle i)
      · change |h| ≤ ηi i
        simpa only [abs_of_pos hh] using hηh.trans (hle i)
    have hne (s : Bool) : (if s then h else -h : ℝ) ≠ 0 := by
      cases s <;> simp [hh.ne']
    have hdata (z : ι × Bool) := hbanks z.1 (if z.2 then h else -h) (hbound z.1 z.2)
    have hvar (z : ι × Bool) :
        eVariationOn (fun t => NoWanderingDomains.stereoEmbed (γ z t : OnePoint ℂ))
          (Icc (u z.1) (v z.1)) ≤ Λ z.1+ENNReal.ofReal (τ*(v z.1-u z.1)) := (hdata z).2.2.2.2
    have hmeta (z : ι × Bool) :
        AnalyticOnNhd ℝ (γ z) (Icc (u z.1) (v z.1)) ∧
        InjOn (γ z) (Icc (u z.1) (v z.1)) ∧
        (∀ t ∈ Icc (u z.1) (v z.1),γ z t ∈ W z.1 ∧ deriv (γ z) t ≠ 0 ∧
          e z.1 (γ z t) = inverseAxisOffsetCoord (d z.1) (if z.2 then h else -h) t ∧
          (e z.1 (γ z t)).re = (if z.2 then h else -h) ∧ dist (γ z t) (δ z.1 t : ℂ) < τ) ∧
        Disjoint (γ z '' Icc (u z.1) (v z.1)) S ∧
        eVariationOn (fun t => NoWanderingDomains.stereoEmbed (γ z t : OnePoint ℂ))
          (Icc (u z.1) (v z.1)) < ∞ ∧
        eVariationOn (fun t => NoWanderingDomains.stereoEmbed (γ z t : OnePoint ℂ))
          (Icc (u z.1) (v z.1)) ≤ Λ z.1+ENNReal.ofReal (τ*(v z.1-u z.1)) := by
      refine ⟨(hdata z).1,(hdata z).2.1,(hdata z).2.2.1,
        (hdata z).2.2.2.1 (hne z.2),?_,hvar z⟩
      exact lt_of_le_of_lt (hvar z) (ENNReal.add_lt_top.mpr ⟨hΛ z.1,ENNReal.ofReal_lt_top⟩)
    have hdis : Pairwise (Disjoint on fun z : ι × Bool => γ z '' Icc (u z.1) (v z.1)) := by
      rintro ⟨i,s⟩ ⟨j,t⟩ hst
      by_cases hij : i = j
      · subst j
        have hsign : s ≠ t := fun heq => hst (Prod.ext rfl heq)
        have hoff : (if s then h else -h : ℝ) ≠ (if t then h else -h : ℝ) := by
          cases s <;> cases t <;> simp_all <;> linarith
        exact hSame i _ _ (hbound i s) (hbound i t) hoff
      · apply disjoint_left.mpr
        rintro x ⟨p,hp,rfl⟩ ⟨q,hq,hqp⟩
        have hpi := (hdata (i,s)).2.2.1 p hp |>.2.2.2.2
        have hqj := (hdata (j,t)).2.2.1 q hq |>.2.2.2.2
        have hxi : γ (i,s) p ∈ thickening ρ (K i) :=
          mem_thickening_iff.mpr ⟨(δ i p : ℂ),⟨p,hp,rfl⟩,hpi.trans_le hτρ⟩
        have hxj : γ (i,s) p ∈ thickening ρ (K j) := by
          rw [← hqp]
          exact mem_thickening_iff.mpr ⟨(δ j q : ℂ),⟨q,hq,rfl⟩,hqj.trans_le hτρ⟩
        exact disjoint_left.mp (hρdis hij) hxi hxj
    refine ⟨hmeta,hdis,?_⟩
    exact finite_bank_variation_subset_total_error γ (fun z => u z.1) (fun z => v z.1)
      (fun z => Λ z.1) τ ε hτ.le (fun z => huv z.1) hbudget hvar
end MCWDClassification
