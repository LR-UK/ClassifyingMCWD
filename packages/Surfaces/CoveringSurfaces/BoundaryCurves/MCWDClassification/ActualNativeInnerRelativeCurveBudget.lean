module
public import MCWDClassification.ActualNativeInnerTraversalBudget
public import MCWDClassification.FiniteOriginalJordanInjectiveTraversalParts
@[expose] public section
noncomputable section
open Set Function Metric MeasureTheory
open scoped ENNReal
namespace MCWDClassification
/-- The ACTUAL relative curve family retains exact original traversal
variation while the native reference budget derives occupied signed labels.
No injective-part family, assignment or variation bound is supplied. -/
theorem actual_native_inner_relative_curve_original_budget
    {ι : Type*} [Fintype ι] {S Ω : Set ℂ} (hΩ : IsOpen Ω)
    (V : Finset S) (G : Finset (Set S))
    (hcompact : ∀ B ∈ G,IsCompact B) (hcover : (⋃ B ∈ G,B) = univ)
    (hpair : ∀ B ∈ G,∀ C ∈ G,B ≠ C →
      Disjoint (B \ (V : Set S)) (C \ (V : Set S)) ∧ B ∩ C ⊆ (V : Set S))
    (δ : G → ℝ → S) (e : G → OpenPartialHomeomorph ℂ ℂ)
    (hei : ∀ i,AnalyticOnNhd ℂ (e i).symm (e i).target)
    (d a b : G → ℝ) (hd : ∀ i,d i ≠ 0) (hab : ∀ i,a i < b i)
    (hδc : ∀ i,ContinuousOn (δ i) (Icc (a i) (b i)))
    (htarget : ∀ i,∀ t ∈ Icc (a i) (b i),(((d i*t : ℝ) : ℂ)*Complex.I) ∈ (e i).target)
    (hparam : ∀ i,∀ t ∈ Icc (a i) (b i),(δ i t : ℂ) = (e i).symm (((d i*t : ℝ) : ℂ)*Complex.I))
    (hclosed : ∀ i : G,(i : Set S) = δ i '' Icc (a i) (b i))
    (hopen : ∀ i : G,(i : Set S) \ (V : Set S) = δ i '' Ioo (a i) (b i))
    (edge : ι → G) (hedge : Injective edge)
    (hrel : ∀ i,∀ t ∈ Ioo (a (edge i)) (b (edge i)),(δ (edge i) t : ℂ) ∈ Ω)
    (Z : Finset ℂ) (hZ : (Z : Set ℂ) ⊆ (Subtype.val : S → ℂ) '' (V : Set S))
    (hends : ∀ i,(δ (edge i) (a (edge i)) : ℂ) ∈ Z ∧ (δ (edge i) (b (edge i)) : ℂ) ∈ Z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ,0 < R ∧ ∀ ρ ∈ Ioo 0 R,
      ∃ (η : ℝ) (u v : G → ℝ),0 < η ∧
        (∀ i : G,a i < u i ∧ u i ≤ v i ∧ v i < b i) ∧
        (∀ i : ι,∀ k : ℝ,|k| ≤ η → ∀ t ∈ Icc (u (edge i)) (v (edge i)),
          inverseAxisOffsetCoord (d (edge i)) k t ∈ (e (edge i)).target ∧
          inverseAxisBank (e (edge i)) (d (edge i)) k t ∈ Ω ∧
          (k ≠ 0 → inverseAxisBank (e (edge i)) (d (edge i)) k t ∉ S)) ∧
        ∀ h ∈ Ioc 0 η,
        let γ := fun z : ι × Bool => inverseAxisBank (e (edge z.1)) (d (edge z.1)) (if z.2 then h else -h)
        let K := selectedAxisObstacle Z (e ∘ edge) (d ∘ edge) (a ∘ edge) (b ∘ edge) ρ h
        ∀ (W : Set ℂ),IsOpen W → W ⊆ Ω → closure (W \ K) ∩ Ω ⊆ W →
        ∀ (κ : Type) [Fintype κ] (Ccurve : κ → Set ℂ) (curves : κ → ActualRelativeCurve Ω),
          (∀ j,OriginalJordanRelativeCurveWitness (Ccurve j) Ω (curves j)) →
          (∀ i j,i ≠ j → Disjoint (curves i).relativeCarrier (curves j).relativeCarrier) →
          (∀ j,(curves j).relativeCarrier ⊆ frontier (W \ K) ∩ Ω) →
          ∃ O : Finset (ι × Bool),
            (∀ z ∈ O,∃ t ∈ Icc (u (edge z.1)) (v (edge z.1)),γ z t ∈ W) ∧
            (∑ j,eVariationOn (fun t => NoWanderingDomains.stereoEmbed ((curves j).trace t : OnePoint ℂ)) univ) ≤
              (∑ z ∈ O,∫⁻ t in Ioo (a (edge z.1)) (b (edge z.1)),ENNReal.ofReal
                (2*‖deriv (inverseAxisBank (e (edge z.1)) (d (edge z.1)) 0) t‖ /
                  (1+‖inverseAxisBank (e (edge z.1)) (d (edge z.1)) 0 t‖^2))) + ENNReal.ofReal ε +
              ∑ (_p : Z),∑ (_s : Bool),ENNReal.ofReal (4*Real.pi*ρ) := by
  classical
  obtain ⟨R,hR,hfactory⟩ := actual_native_inner_traversal_original_budget hΩ V G hcompact hcover hpair
    δ e hei d a b hd hab hδc htarget hparam hclosed hopen edge hedge hrel Z hZ hends hε
  refine ⟨R,hR,?_⟩
  intro ρ hρ
  obtain ⟨η,u,v,hη,hbr,hrect,hdata⟩ := hfactory ρ hρ
  refine ⟨η,u,v,hη,hbr,hrect,?_⟩
  intro h hh
  dsimp only
  intro W hW hWΩ hcl κ _ Ccurve curves hwitness hdis hcarrier
  let F := fun z : ℂ => NoWanderingDomains.stereoEmbed (z : OnePoint ℂ)
  obtain ⟨Part,inst,aPart,bPart,γ,_hγi,_hγopen,_hγclosure,_hγdis,_hγvar,
    Γ,_hΓ,hΓi,hΓopen,_hΓclosure,hΓdis,hTotal⟩ :=
    finite_original_jordan_relative_curve_injective_parts (Idx := κ) (Ω := Ω) F Ccurve curves hwitness hdis
  let : ∀ i,Fintype (Part i) := inst
  let ψ : (Σ i,Part i) → ℝ → ℂ := fun j => (Γ j).extend
  have hψc (j) : ContinuousOn (ψ j) (Icc (0 : ℝ) 1) := (Γ j).continuous_extend.continuousOn
  have hψi (j) : InjOn (ψ j) (Icc (0 : ℝ) 1) := by
    intro s hs t ht heq
    change (Γ j).extend s = (Γ j).extend t at heq
    rw [(Γ j).extend_apply hs,(Γ j).extend_apply ht] at heq
    exact congrArg Subtype.val (hΓi j heq)
  have hψ (j) : ψ j '' Ioo (0 : ℝ) 1 ⊆ frontier (W \ selectedAxisObstacle Z
      (e ∘ edge) (d ∘ edge) (a ∘ edge) (b ∘ edge) ρ h) ∩ Ω := by
    rintro z ⟨t,ht,rfl⟩
    have htt : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have hh := hcarrier j.1 (hΓopen j ⟨⟨t,htt⟩,ht,rfl⟩)
    simpa only [ψ,(Γ j).extend_apply htt] using hh
  have hψdis : Pairwise (Disjoint on fun j => ψ j '' Ioo (0 : ℝ) 1) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro z ⟨s,hs,hsz⟩ ⟨t,ht,htz⟩
    change (Γ i).extend s = z at hsz
    change (Γ j).extend t = z at htz
    rw [(Γ i).extend_apply (Ioo_subset_Icc_self hs)] at hsz
    rw [(Γ j).extend_apply (Ioo_subset_Icc_self ht)] at htz
    exact disjoint_left.mp (hΓdis i j hij)
      ⟨⟨s,Ioo_subset_Icc_self hs⟩,hs,hsz⟩ ⟨⟨t,Ioo_subset_Icc_self ht⟩,ht,htz⟩
  obtain ⟨O,hO,hbound⟩ := hdata h hh W hW hWΩ hcl (Σ i,Part i) ψ hψc hψi hψ hψdis
  refine ⟨O,hO,?_⟩
  calc
    _ = ∑ j,eVariationOn (fun t => F (Γ j t)) univ := hTotal
    _ = ∑ j,eVariationOn (fun t => F (ψ j t)) (Icc (0 : ℝ) 1) := by
      apply Finset.sum_congr rfl
      intro j _
      exact path_extend_unit_metric_variation (Γ j) F
    _ ≤ _ := hbound
end MCWDClassification
