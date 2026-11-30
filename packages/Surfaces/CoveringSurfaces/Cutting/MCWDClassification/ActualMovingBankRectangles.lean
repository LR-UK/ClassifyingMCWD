module
public import MCWDClassification.FinitePhysicalMiddleBankCuts
public import MCWDClassification.FinitePhysicalSignedBankFamily
@[expose] public section
noncomputable section
open Set Function Metric MeasureTheory
open scoped ENNReal
namespace MCWDClassification

/-- Retain the SAME full analytic bank rectangles and moving cuts.
Moving cuts of the actual original relative edges inherit a single
pairwise-disjoint signed-bank family, whole-carrier avoidance, all-vertex
avoidance and the original analytic-length budget. Fixed trim brackets are
derived from the cuts, not assumed. Peripheral edges are not displaced:
only the explicitly indexed edges whose open carriers lie in Omega occur. -/
theorem finite_actual_moving_banks_with_rectangles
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
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ,0 < R ∧ ∀ ρ ∈ Ioo 0 R,
      Pairwise (fun p q : V => Disjoint (closedBall ((p : S) : ℂ) ρ) (closedBall ((q : S) : ℂ) ρ)) ∧
      ∃ (η : ℝ) (τ₀ τ₁ : G → ℝ → ℝ) (u v : G → ℝ),0 < η ∧
        (∀ i : G,a i < u i ∧ u i ≤ v i ∧ v i < b i) ∧
        (∀ i : ι,∀ k : ℝ,|k| ≤ η → ∀ t ∈ Icc (u (edge i)) (v (edge i)),
          inverseAxisOffsetCoord (d (edge i)) k t ∈ (e (edge i)).target ∧
          inverseAxisBank (e (edge i)) (d (edge i)) k t ∈ Ω ∧
          (k ≠ 0 → inverseAxisBank (e (edge i)) (d (edge i)) k t ∉ S)) ∧
        ∀ h : ℝ,0 < h → h ≤ η →
        let γ := fun z : ι × Bool => inverseAxisBank (e (edge z.1)) (d (edge z.1)) (if z.2 then h else -h)
        let l := fun z : ι × Bool => τ₀ (edge z.1) (if z.2 then h else -h)
        let r := fun z : ι × Bool => τ₁ (edge z.1) (if z.2 then h else -h)
        (∀ z : ι × Bool,a (edge z.1) < l z ∧ l z < r z ∧ r z < b (edge z.1)) ∧
        Pairwise (Disjoint on fun z : ι × Bool => γ z '' Icc (l z) (r z)) ∧
        (∀ z : ι × Bool,InjOn (γ z) (Icc (l z) (r z)) ∧
          γ z '' Icc (l z) (r z) ⊆ Ω \ S ∧
          γ z (l z) ∈ sphere (δ (edge z.1) (a (edge z.1)) : ℂ) ρ ∧
          γ z (r z) ∈ sphere (δ (edge z.1) (b (edge z.1)) : ℂ) ρ ∧
          (∀ p : V,Disjoint (γ z '' Ioo (l z) (r z)) (closedBall ((p : S) : ℂ) ρ)) ∧
          (∀ p : V,∀ w ∈ γ z '' Icc (l z) (r z),w ∈ sphere ((p : S) : ℂ) ρ → w = γ z (l z) ∨ w = γ z (r z))) ∧
        (∀ z : ι × Bool,u (edge z.1) ≤ l z ∧ r z ≤ v (edge z.1)) ∧
        ∀ J : Finset (ι × Bool),
          (∑ z ∈ J,eVariationOn (fun t => NoWanderingDomains.stereoEmbed (γ z t : OnePoint ℂ)) (Icc (l z) (r z))) ≤
          (∑ z ∈ J,∫⁻ t in Ioo (a (edge z.1)) (b (edge z.1)),ENNReal.ofReal
            (2*‖deriv (inverseAxisBank (e (edge z.1)) (d (edge z.1)) 0) t‖ /
              (1+‖inverseAxisBank (e (edge z.1)) (d (edge z.1)) 0 t‖^2))) + ENNReal.ofReal ε := by
  classical
  obtain ⟨R,hR,hcuts⟩ := finite_physical_middle_banks_avoid_all_vertex_disks
    V G δ e hei d a b hd hab htarget hparam hclosed hopen
  refine ⟨R,hR,?_⟩
  intro ρ hρ
  obtain ⟨hdis,ηc,τ₀,τ₁,u,v,hηc,_hcont,hbr,hcut⟩ := hcuts ρ hρ
  have hAi : Injective (fun i : ι => (edge i : Set S)) := Subtype.val_injective.comp hedge
  have hf := finite_actual_trimmed_signed_bank_family hΩ V G hcompact hcover hpair
    (fun i => (edge i : Set S)) (fun i => (edge i).property) hAi
    (fun i => δ (edge i)) (fun i => a (edge i)) (fun i => b (edge i))
    (fun i => u (edge i)) (fun i => v (edge i)) (fun i => hδc (edge i))
    (fun i => hclosed (edge i)) (fun i => hopen (edge i)) hrel
    (fun i => e (edge i)) (fun i => hei (edge i)) (fun i => d (edge i))
    (fun i => hd (edge i)) (fun i => htarget (edge i)) (fun i => hparam (edge i))
    (fun i => (hbr (edge i)).1) (fun i => (hbr (edge i)).2.1) (fun i => (hbr (edge i)).2.2) hε
  dsimp only at hf
  obtain ⟨_hΛ,σ,_hσ,_hσε,_hσsum,W,hW,ηb,hηb,hbanks⟩ := hf
  refine ⟨hdis,min ηc ηb,τ₀,τ₁,u,v,lt_min hηc hηb,hbr,?_,?_⟩
  · intro i k hk t ht
    by_cases hk0 : k = 0
    · subst k
      have htopen : t ∈ Ioo (a (edge i)) (b (edge i)) :=
        ⟨(hbr (edge i)).1.trans_le ht.1,ht.2.trans_lt (hbr (edge i)).2.2⟩
      have hzero := htarget (edge i) t (Ioo_subset_Icc_self htopen)
      have hparamzero : inverseAxisBank (e (edge i)) (d (edge i)) 0 t = (δ (edge i) t : ℂ) := by
        simpa only [inverseAxisBank,inverseAxisOffsetCoord,Complex.ofReal_zero,zero_add] using
          (hparam (edge i) t (Ioo_subset_Icc_self htopen)).symm
      refine ⟨?_,?_,fun h => False.elim (h rfl)⟩
      · simpa only [inverseAxisOffsetCoord,Complex.ofReal_zero,zero_add] using hzero
      · rw [hparamzero]
        exact hrel i t htopen
    · let sign : Bool := decide (0 < k)
      have hsign : (if sign then |k| else -|k| : ℝ) = k := by
        by_cases hp : 0 < k
        · simp only [sign,decide_eq_true hp,ite_true,abs_of_pos hp]
        · have hn : k < 0 := lt_of_le_of_ne (le_of_not_gt hp) hk0
          simp only [sign,decide_eq_false hp,Bool.false_eq_true,ite_false,abs_of_neg hn,neg_neg]
      have hb := (hbanks |k| (abs_pos.mpr hk0) (hk.trans (min_le_right _ _))).1 (i,sign)
      have hm := hb.2.2.1 t ht
      have hsource := ((hW i).2.1 hm.1).2
      have htargetk := (e (edge i)).map_source hsource
      rw [hm.2.2.1] at htargetk
      refine ⟨?_,?_,fun _ => ?_⟩
      · simpa only [hsign] using htargetk
      · simpa only [hsign] using ((hW i).2.1 hm.1).1
      · simpa only [hsign] using (fun hs => disjoint_left.mp hb.2.2.2.1 ⟨t,ht,rfl⟩ hs)
  · intro h hpos hh
    let γ := fun z : ι × Bool => inverseAxisBank (e (edge z.1)) (d (edge z.1)) (if z.2 then h else -h)
    let l := fun z : ι × Bool => τ₀ (edge z.1) (if z.2 then h else -h)
    let r := fun z : ι × Bool => τ₁ (edge z.1) (if z.2 then h else -h)
    have hsign (z : ι × Bool) : |if z.2 then h else -h| ≤ ηc := by
      split <;> simpa only [abs_neg,abs_of_pos hpos] using hh.trans (min_le_left _ _)
    have hc (z : ι × Bool) := hcut (edge z.1) (if z.2 then h else -h) (hsign z)
    have hsub (z : ι × Bool) : Icc (l z) (r z) ⊆ Icc (u (edge z.1)) (v (edge z.1)) :=
      Icc_subset_Icc (hc z).2.2.2.2.2.2.2.1 (hc z).2.2.2.2.2.2.2.2
    obtain ⟨hb,hbd,hbudget⟩ := hbanks h hpos (hh.trans (min_le_right _ _))
    refine ⟨fun z => ⟨(hc z).1,(hc z).2.1,(hc z).2.2.1⟩,?_,?_,
      fun z => ⟨(hc z).2.2.2.2.2.2.2.1,(hc z).2.2.2.2.2.2.2.2⟩,?_⟩
    · intro z w hzw
      exact (hbd hzw).mono (image_mono (hsub z)) (image_mono (hsub w))
    · intro z
      refine ⟨(hb z).2.1.mono (hsub z),?_,(hc z).2.2.2.1,(hc z).2.2.2.2.1,?_,(hc z).2.2.2.2.2.2.1⟩
      · rintro w ⟨t,ht,rfl⟩
        have ht' := hsub z ht
        exact ⟨(hW z.1).2.1 (((hb z).2.2.1 t ht').1) |>.1,
          fun hs => disjoint_left.mp (hb z).2.2.2.1 ⟨t,ht',rfl⟩ hs⟩
      · intro p
        apply disjoint_left.mpr
        rintro w ⟨t,ht,rfl⟩ hw
        exact (hc z).2.2.2.2.2.1 p t ht hw
    · intro J
      calc
        _ ≤ ∑ z ∈ J,eVariationOn (fun t => NoWanderingDomains.stereoEmbed (γ z t : OnePoint ℂ))
            (Icc (u (edge z.1)) (v (edge z.1))) :=
          Finset.sum_le_sum (fun z _ => eVariationOn.mono _ (hsub z))
        _ ≤ _ := hbudget J
        _ ≤ _ := by
          apply add_le_add
          · apply Finset.sum_le_sum
            intro z _hz
            exact lintegral_mono_set (Ioo_subset_Ioo (hbr (edge z.1)).1.le (hbr (edge z.1)).2.2.le)
          · exact le_rfl

end MCWDClassification
