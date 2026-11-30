module
public import MCWDClassification.ActualNativeInnerReferenceSubdivision
public import MCWDClassification.FiniteReferenceFamilyVariation
@[expose] public section
noncomputable section
open Set Function Metric MeasureTheory
open scoped ENNReal
namespace MCWDClassification
set_option maxHeartbeats 2000000

/-- The ACTUAL selected-axis inner region supplies the original signed-bank
budget for ANY finite once-through relative traversal family. Finite seams,
reference assignment and all used-bank occupation samples are derived.
Each used bank is charged once; the only extra costs are the arbitrarily
small original bank error and TWO fixed circle references per selected vertex. -/
theorem actual_native_inner_traversal_original_budget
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
        ∀ (κ : Type*) [Fintype κ] (ψ : κ → ℝ → ℂ),
          (∀ j,ContinuousOn (ψ j) (Icc 0 1)) → (∀ j,InjOn (ψ j) (Icc 0 1)) →
          (∀ j,ψ j '' Ioo 0 1 ⊆ frontier (W \ K) ∩ Ω) →
          Pairwise (Disjoint on fun j => ψ j '' Ioo 0 1) →
          ∃ O : Finset (ι × Bool),
            (∀ z ∈ O,∃ t ∈ Icc (u (edge z.1)) (v (edge z.1)),γ z t ∈ W) ∧
            (∑ j,eVariationOn (fun t => NoWanderingDomains.stereoEmbed (ψ j t : OnePoint ℂ)) (Icc 0 1)) ≤
              (∑ z ∈ O,∫⁻ t in Ioo (a (edge z.1)) (b (edge z.1)),ENNReal.ofReal
                (2*‖deriv (inverseAxisBank (e (edge z.1)) (d (edge z.1)) 0) t‖ /
                  (1+‖inverseAxisBank (e (edge z.1)) (d (edge z.1)) 0 t‖^2))) + ENNReal.ofReal ε +
              ∑ (_p : Z),∑ (_s : Bool),ENNReal.ofReal (4*Real.pi*ρ) := by
  classical
  obtain ⟨R,hR,hfactory⟩ := actual_native_inner_reference_subdivision hΩ V G hcompact hcover hpair
    δ e hei d a b hd hab hδc htarget hparam hclosed hopen edge hedge hrel Z hZ hends hε
  refine ⟨R,hR,?_⟩
  intro ρ hρ
  obtain ⟨η,τ₀,τ₁,u,v,hη,hbr,hrect,hdata⟩ := hfactory ρ hρ
  refine ⟨η,u,v,hη,hbr,hrect,?_⟩
  intro h hh
  obtain ⟨β,hβ,htrim,hT,hξ,hξpair,hfront,hbudget,_hassign⟩ := hdata h hh
  let γ := fun z : ι × Bool => inverseAxisBank (e (edge z.1)) (d (edge z.1)) (if z.2 then h else -h)
  let l := fun z : ι × Bool => τ₀ (edge z.1) (if z.2 then h else -h)
  let r := fun z : ι × Bool => τ₁ (edge z.1) (if z.2 then h else -h)
  let ξ : Sum (ι × Bool) (Z × Bool) → ℝ → ℂ := Sum.elim γ (fun j => β j.1 j.2)
  let lo : Sum (ι × Bool) (Z × Bool) → ℝ := Sum.elim l (fun _ => 0)
  let up : Sum (ι × Bool) (Z × Bool) → ℝ := Sum.elim r (fun _ => 1)
  let T : Set ℂ := ((range fun z => γ z (l z)) ∪ (range fun z => γ z (r z))) ∪
    (range fun p : Z => (p : ℂ)+(ρ : ℂ)) ∪ (range fun p : Z => (p : ℂ)-(ρ : ℂ))
  let P := fun i => ξ i '' Icc (lo i) (up i)
  let K := selectedAxisObstacle Z (e ∘ edge) (d ∘ edge) (a ∘ edge) (b ∘ edge) ρ h
  let F := fun z : ℂ => NoWanderingDomains.stereoEmbed (z : OnePoint ℂ)
  dsimp only
  intro W hW hWΩ hcl κ _ ψ hψc hψi hψ hψdis
  have hrel := relative_inner_region_frontier_eq hW hWΩ hcl
  have hPc : ∀ i,IsClosed (P i) := fun i => (isCompact_Icc.image_of_continuousOn (hξ i).2.1).isClosed
  have hψcover (j : κ) : ψ j '' Icc 0 1 ⊆ ⋃ i,P i := by
    have hopenCover : ψ j '' Ioo 0 1 ⊆ ⋃ i,P i := by
      intro z hz
      exact hfront ((hrel ▸ hψ j hz).1)
    have hclosure : closure (Ioo (0 : ℝ) 1) = Icc 0 1 := closure_Ioo zero_ne_one
    have hc : ContinuousOn (ψ j) (closure (Ioo (0 : ℝ) 1)) := hclosure ▸ hψc j
    have him := hc.image_closure
    rw [hclosure] at him
    exact him.trans (closure_minimal hopenCover (isClosed_iUnion_of_finite hPc))
  obtain ⟨E,piece,hE,hass,_hEc,_hdis,hcharge⟩ := finite_reference_family_original_variation
    ξ lo up (fun i => (hξ i).2.1) (fun i => (hξ i).2.2) T hT hξpair ψ hψc hψi hψcover hψdis F
  let J : Finset (Sum (ι × Bool) (Z × Bool)) := Finset.univ.image (fun q : (Σ j,E j) => piece q.1 q.2)
  let O : Finset (ι × Bool) := J.toLeft
  refine ⟨O,?_,?_⟩
  · intro z hz
    have hzJ : Sum.inl z ∈ J := Finset.mem_toLeft.mp hz
    obtain ⟨q,_hq,hlabel⟩ := Finset.mem_image.mp hzJ
    let t := (q.2.val.1+q.2.val.2)/2
    have hq := hE q.1 q.2 q.2.property
    have htq : t ∈ Ioo q.2.val.1 q.2.val.2 := by dsimp [t];constructor <;> linarith [hq.2.1]
    have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨hq.1.trans_lt htq.1,htq.2.trans_le hq.2.2⟩
    have htW : ψ q.1 t ∈ W := (hrel ▸ hψ q.1 ⟨t,ht,rfl⟩).2
    have htp := hass q.1 q.2 ⟨t,Ioo_subset_Icc_self htq,rfl⟩
    rw [hlabel] at htp
    obtain ⟨s,hs,heq⟩ := htp
    refine ⟨s,⟨(htrim z).1.trans hs.1,hs.2.trans (htrim z).2⟩,?_⟩
    change ξ (Sum.inl z) s ∈ W
    rw [heq]
    exact htW
  · have hcircle :
        (∑ j ∈ J.toRight,eVariationOn (F ∘ β j.1 j.2) (Icc 0 1)) ≤
          ∑ (_p : Z),∑ (_s : Bool),ENNReal.ofReal (4*Real.pi*ρ) := by
      calc
        _ ≤ ∑ j ∈ J.toRight,ENNReal.ofReal (4*Real.pi*ρ) :=
          Finset.sum_le_sum (fun j _ => (hβ j.1 j.2).2)
        _ ≤ ∑ _j : Z × Bool,ENNReal.ofReal (4*Real.pi*ρ) :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = _ := Fintype.sum_prod_type (fun _j : Z × Bool => ENNReal.ofReal (4*Real.pi*ρ))
    calc
      _ ≤ ∑ i ∈ J,eVariationOn (F ∘ ξ i) (Icc (lo i) (up i)) := hcharge
      _ = (∑ z ∈ O,eVariationOn (F ∘ γ z) (Icc (l z) (r z))) +
          ∑ j ∈ J.toRight,eVariationOn (F ∘ β j.1 j.2) (Icc 0 1) :=
        Finset.sum_sum_eq_sum_toLeft_add_sum_toRight J _
      _ ≤ _ := add_le_add (hbudget O) hcircle
end MCWDClassification
