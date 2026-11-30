module
public import MCWDClassification.ActualWholeBankMiddleCarrier
public import MCWDClassification.SelectedStripObstacleFrontier
public import MCWDClassification.FiniteCompactBankSeparation
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification

/-- Exact finite physical-piece cover of the ACTUAL selected obstacle
frontier. The full original banks are replaced by their moving middle
intervals using derived whole-edge circle sides. Supplied cuts need only
be actual endpoint-circle intersections; no cover or seam conclusion is assumed. -/
theorem actual_selected_obstacle_frontier_middle_cover
    {ι : Type*} [Fintype ι] (Z : Finset ℂ)
    (e : ι → OpenPartialHomeomorph ℂ ℂ)
    (hei : ∀ i,AnalyticOnNhd ℂ (e i).symm (e i).target)
    (d a b : ι → ℝ) (hd : ∀ i,d i ≠ 0) (hab : ∀ i,a i < b i)
    (htarget : ∀ i,∀ t ∈ Icc (a i) (b i),inverseAxisOffsetCoord (d i) 0 t ∈ (e i).target)
    (hends : ∀ i,inverseAxisBank (e i) (d i) 0 (a i) ∈ Z ∧
      inverseAxisBank (e i) (d i) 0 (b i) ∈ Z) :
    ∃ R : ℝ,0 < R ∧ ∀ ρ ∈ Ioo 0 R,∃ η : ℝ,0 < η ∧
      ∀ h ∈ Ioc 0 η,∀ l r : (ι × Bool) → ℝ,
      (∀ z,l z ∈ Icc (a z.1) (b z.1) ∧ r z ∈ Icc (a z.1) (b z.1) ∧
        inverseAxisBank (e z.1) (d z.1) (if z.2 then h else -h) (l z) ∈
          sphere (inverseAxisBank (e z.1) (d z.1) 0 (a z.1)) ρ ∧
        inverseAxisBank (e z.1) (d z.1) (if z.2 then h else -h) (r z) ∈
          sphere (inverseAxisBank (e z.1) (d z.1) 0 (b z.1)) ρ) →
      let K := selectedAxisObstacle Z e d a b ρ h
      let B := (⋃ p ∈ Z,sphere p ρ) ∪ ⋃ z : ι × Bool,
        inverseAxisBank (e z.1) (d z.1) (if z.2 then h else -h) '' Icc (l z) (r z)
      frontier K = B ∩ closure Kᶜ ∧
      (∀ z,ContinuousOn (inverseAxisBank (e z.1) (d z.1) (if z.2 then h else -h))
        (Icc (l z) (r z))) := by
  classical
  choose R hR hwhole using fun i => actual_whole_bank_middle_carrier (e i) (hei i) (hd i) (hab i) (htarget i)
  obtain ⟨R₀,hR₀,hRle⟩ := finite_positive_family_common_lower_bound R hR
  refine ⟨R₀,hR₀,?_⟩
  intro ρ hρ
  choose η₀ hη₀ hmiddle using fun i => hwhole i ρ ⟨hρ.1,hρ.2.trans_le (hRle i)⟩
  choose η₁ hη₁ hcoord hcontrol _hdis using fun i =>
    inverse_axis_parallel_banks_uniform_spherical_control (e i) (hei i) (hd i) (htarget i) hρ.1
  obtain ⟨σ₀,hσ₀,hσ₀le⟩ := finite_positive_family_common_lower_bound η₀ hη₀
  obtain ⟨σ₁,hσ₁,hσ₁le⟩ := finite_positive_family_common_lower_bound η₁ hη₁
  refine ⟨min σ₀ σ₁,lt_min hσ₀ hσ₁,?_⟩
  intro h hh l r hcuts
  have hoff (z : ι × Bool) : |if z.2 then h else -h| ≤ h := by
    split <;> simp only [abs_neg,abs_of_pos hh.1,le_refl]
  have hh₀ (i : ι) : h ≤ η₀ i := hh.2.trans ((min_le_left _ _).trans (hσ₀le i))
  have hh₁ (i : ι) : h ≤ η₁ i := hh.2.trans ((min_le_right _ _).trans (hσ₁le i))
  have hmid (z : ι × Bool) := hmiddle z.1 (if z.2 then h else -h)
    ((hoff z).trans (hh₀ z.1)) (l z) (r z) (hcuts z).1 (hcuts z).2.1
    (hcuts z).2.2.1 (hcuts z).2.2.2
  have hfront := selected_strip_obstacle_frontier_eq_exposed_banks_circles Z e d a b hd hab
    hρ.1 hh.1.le (fun i k hk => hcoord i k (hk.trans (hh₁ i))) hends
    (fun i k hk t ht => ((hcontrol i k (hk.trans (hh₁ i))).2.2 t ht).2.2.1)
  let K := selectedAxisObstacle Z e d a b ρ h
  have hball (p : ℂ) (hp : p ∈ Z) : ball p ρ ⊆ interior K := by
    apply interior_maximal ?_ isOpen_ball
    intro z hz
    exact Or.inl (mem_iUnion₂.mpr ⟨p,hp,ball_subset_closedBall hz⟩)
  constructor
  · rw [hfront]
    ext w
    constructor
    · rintro ⟨hwb,hwcl⟩
      refine ⟨?_,hwcl⟩
      rcases hwb with hc | hb
      · exact Or.inl hc
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hb
        have hchoose : ∃ z : ι × Bool,w ∈ inverseAxisBank (e z.1) (d z.1)
            (if z.2 then h else -h) '' Icc (a z.1) (b z.1) := by
          rcases hi with hi | hi
          · exact ⟨(i,false),hi⟩
          · exact ⟨(i,true),hi⟩
        obtain ⟨z,hz⟩ := hchoose
        have houtside : w ∉ ball (inverseAxisBank (e z.1) (d z.1) 0 (a z.1)) ρ ∪
            ball (inverseAxisBank (e z.1) (d z.1) 0 (b z.1)) ρ := by
          rw [closure_compl] at hwcl
          rintro (ha | hb)
          · exact hwcl (hball _ (hends z.1).1 ha)
          · exact hwcl (hball _ (hends z.1).2 hb)
        exact Or.inr (mem_iUnion.mpr ⟨z,(hmid z).2.1 ▸ ⟨hz,houtside⟩⟩)
    · rintro ⟨hwb,hwcl⟩
      refine ⟨?_,hwcl⟩
      rcases hwb with hc | hb
      · exact Or.inl hc
      · obtain ⟨z,hz⟩ := mem_iUnion.mp hb
        have hzfull := ((hmid z).2.1.symm ▸ hz).1
        apply Or.inr
        apply mem_iUnion.mpr
        refine ⟨z.1,?_⟩
        cases hzsign : z.2
        · exact Or.inl (by simpa only [hzsign,Bool.false_eq_true,ite_false] using hzfull)
        · exact Or.inr (by simpa only [hzsign,ite_true] using hzfull)
  · intro z
    exact ((hcontrol z.1 (if z.2 then h else -h) ((hoff z).trans (hh₁ z.1))).1.continuousOn).mono
      (Icc_subset_Icc (hcuts z).1.1 (hcuts z).2.1.2)
end MCWDClassification
