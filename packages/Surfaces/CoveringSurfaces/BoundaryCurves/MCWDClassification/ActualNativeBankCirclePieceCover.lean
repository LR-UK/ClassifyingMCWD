module
public import MCWDClassification.ActualMovingBankRectangles
public import MCWDClassification.ActualSelectedObstacleMiddleCover
public import MCWDClassification.FiniteMiddleBankCircleSeams
@[expose] public section
noncomputable section
open Set Function Metric MeasureTheory
open scoped ENNReal
namespace MCWDClassification

/-- Derive the finite original-bank/circle piece cover and its actual finite
seams from the native physical graph. Both signed banks retain their labels
and the original once-per-bank metric budget. Only the specified relative
edges are displaced; the selected vertices are actual original vertices. -/
theorem actual_native_inner_bank_circle_piece_cover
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
      ∃ (η : ℝ) (τ₀ τ₁ : G → ℝ → ℝ) (u v : G → ℝ),0 < η ∧
        (∀ i : G,a i < u i ∧ u i ≤ v i ∧ v i < b i) ∧
        (∀ i : ι,∀ k : ℝ,|k| ≤ η → ∀ t ∈ Icc (u (edge i)) (v (edge i)),
          inverseAxisOffsetCoord (d (edge i)) k t ∈ (e (edge i)).target ∧
          inverseAxisBank (e (edge i)) (d (edge i)) k t ∈ Ω ∧
          (k ≠ 0 → inverseAxisBank (e (edge i)) (d (edge i)) k t ∉ S)) ∧
        ∀ h ∈ Ioc 0 η,
        let γ := fun z : ι × Bool => inverseAxisBank (e (edge z.1)) (d (edge z.1)) (if z.2 then h else -h)
        let l := fun z : ι × Bool => τ₀ (edge z.1) (if z.2 then h else -h)
        let r := fun z : ι × Bool => τ₁ (edge z.1) (if z.2 then h else -h)
        let P : Sum (ι × Bool) Z → Set ℂ := Sum.elim (fun z => γ z '' Icc (l z) (r z)) (fun p => sphere (p : ℂ) ρ)
        let M : Set ℂ := (range fun z => γ z (l z)) ∪ (range fun z => γ z (r z))
        let K := selectedAxisObstacle Z (e ∘ edge) (d ∘ edge) (a ∘ edge) (b ∘ edge) ρ h
        (∀ z,a (edge z.1) < l z ∧ l z < r z ∧ r z < b (edge z.1)) ∧
        (∀ z,ContinuousOn (γ z) (Icc (l z) (r z)) ∧ InjOn (γ z) (Icc (l z) (r z)) ∧
          γ z '' Icc (l z) (r z) ⊆ Ω \ S) ∧
        (∀ z,u (edge z.1) ≤ l z ∧ r z ≤ v (edge z.1)) ∧
        M.Finite ∧ (∀ i,IsCompact (P i)) ∧
        (∀ i j,i ≠ j → P i ∩ P j ⊆ M) ∧
        frontier K ⊆ ⋃ i,P i ∧
        (∀ J : Finset (ι × Bool),
          (∑ z ∈ J,eVariationOn (fun t => NoWanderingDomains.stereoEmbed (γ z t : OnePoint ℂ)) (Icc (l z) (r z))) ≤
          (∑ z ∈ J,∫⁻ t in Ioo (a (edge z.1)) (b (edge z.1)),ENNReal.ofReal
            (2*‖deriv (inverseAxisBank (e (edge z.1)) (d (edge z.1)) 0) t‖ /
              (1+‖inverseAxisBank (e (edge z.1)) (d (edge z.1)) 0 t‖^2))) + ENNReal.ofReal ε) := by
  classical
  have hp (i : G) (t : ℝ) (ht : t ∈ Icc (a i) (b i)) :
      (δ i t : ℂ) = inverseAxisBank (e i) (d i) 0 t := by
    simpa only [inverseAxisBank,inverseAxisOffsetCoord,Complex.ofReal_zero,zero_add] using hparam i t ht
  have ht (i : ι) : ∀ t ∈ Icc (a (edge i)) (b (edge i)),
      inverseAxisOffsetCoord (d (edge i)) 0 t ∈ (e (edge i)).target := by
    simpa only [inverseAxisOffsetCoord,Complex.ofReal_zero,zero_add] using htarget (edge i)
  have he (i : ι) : inverseAxisBank (e (edge i)) (d (edge i)) 0 (a (edge i)) ∈ Z ∧
      inverseAxisBank (e (edge i)) (d (edge i)) 0 (b (edge i)) ∈ Z := by
    rw [← hp _ _ (left_mem_Icc.mpr (hab _).le),← hp _ _ (right_mem_Icc.mpr (hab _).le)]
    exact hends i
  obtain ⟨Rc,hRc,hcoverc⟩ := actual_selected_obstacle_frontier_middle_cover Z (e ∘ edge)
    (fun i => hei (edge i)) (d ∘ edge) (a ∘ edge) (b ∘ edge)
    (fun i => hd (edge i)) (fun i => hab (edge i)) ht he
  obtain ⟨Rb,hRb,hbanks⟩ := finite_actual_moving_banks_with_rectangles hΩ V G hcompact hcover hpair
    δ e hei d a b hd hab hδc htarget hparam hclosed hopen edge hedge hrel hε
  refine ⟨min Rc Rb,lt_min hRc hRb,?_⟩
  intro ρ hρ
  obtain ⟨ηc,hηc,hcoverdata⟩ := hcoverc ρ ⟨hρ.1,hρ.2.trans_le (min_le_left _ _)⟩
  obtain ⟨hdisk,ηb,τ₀,τ₁,u,v,hηb,hbr,hrect,hbank⟩ := hbanks ρ ⟨hρ.1,hρ.2.trans_le (min_le_right _ _)⟩
  refine ⟨min ηc ηb,τ₀,τ₁,u,v,lt_min hηc hηb,hbr,?_,?_⟩
  · exact fun i k hk => hrect i k (hk.trans (min_le_right _ _))
  intro h hh
  obtain ⟨hb,hbd,hbdata,hbtrim,hbudget⟩ := hbank h hh.1 (hh.2.trans (min_le_right _ _))
  let γ := fun z : ι × Bool => inverseAxisBank (e (edge z.1)) (d (edge z.1)) (if z.2 then h else -h)
  let l := fun z : ι × Bool => τ₀ (edge z.1) (if z.2 then h else -h)
  let r := fun z : ι × Bool => τ₁ (edge z.1) (if z.2 then h else -h)
  have hcuts (z : ι × Bool) : l z ∈ Icc (a (edge z.1)) (b (edge z.1)) ∧
      r z ∈ Icc (a (edge z.1)) (b (edge z.1)) ∧
      γ z (l z) ∈ sphere (inverseAxisBank (e (edge z.1)) (d (edge z.1)) 0 (a (edge z.1))) ρ ∧
      γ z (r z) ∈ sphere (inverseAxisBank (e (edge z.1)) (d (edge z.1)) 0 (b (edge z.1))) ρ := by
    refine ⟨⟨(hb z).1.le,((hb z).2.1.trans (hb z).2.2).le⟩,
      ⟨((hb z).1.trans (hb z).2.1).le,(hb z).2.2.le⟩,?_,?_⟩
    · simpa only [hp _ _ (left_mem_Icc.mpr (hab _).le)] using (hbdata z).2.2.1
    · simpa only [hp _ _ (right_mem_Icc.mpr (hab _).le)] using (hbdata z).2.2.2.1
  obtain ⟨hfront,hcont⟩ := hcoverdata h ⟨hh.1,hh.2.trans (min_le_left _ _)⟩ l r hcuts
  have hdiskZ : Pairwise (Disjoint on fun p : Z => closedBall (p : ℂ) ρ) := by
    intro p q hpq
    obtain ⟨vp,hvp,heqp⟩ := hZ p.property
    obtain ⟨vq,hvq,heqq⟩ := hZ q.property
    have hvne : (⟨vp,hvp⟩ : V) ≠ ⟨vq,hvq⟩ := by
      intro heq
      apply hpq
      apply Subtype.ext
      exact heqp.symm.trans ((congrArg (fun x : V => ((x : S) : ℂ)) heq).trans heqq)
    simpa only [heqp,heqq] using hdisk hvne
  have hinc (z : ι × Bool) (p : Z) (w : ℂ) (hw : w ∈ γ z '' Icc (l z) (r z))
      (hws : w ∈ sphere (p : ℂ) ρ) : w = γ z (l z) ∨ w = γ z (r z) := by
    obtain ⟨vp,hvp,heqp⟩ := hZ p.property
    apply (hbdata z).2.2.2.2.2 ⟨vp,hvp⟩ w hw
    simpa only [heqp] using hws
  obtain ⟨hM,hPc,hPi⟩ := finite_middle_bank_circle_seams γ l r (fun p : Z => (p : ℂ)) ρ hcont hbd hdiskZ hinc
  refine ⟨hb,fun z => ⟨hcont z,(hbdata z).1,(hbdata z).2.1⟩,hbtrim,hM,hPc,hPi,?_,hbudget⟩
  intro w hw
  have hwb := (hfront ▸ hw).1
  rcases hwb with hc | hm
  · obtain ⟨p,hp,hwp⟩ := mem_iUnion₂.mp hc
    exact mem_iUnion.mpr ⟨Sum.inr ⟨p,hp⟩,hwp⟩
  · obtain ⟨z,hz⟩ := mem_iUnion.mp hm
    exact mem_iUnion.mpr ⟨Sum.inl z,hz⟩
end MCWDClassification
