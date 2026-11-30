module
public import MCWDClassification.ActualAxisClosedStrips
public import MCWDClassification.FiniteCompactBankSeparation
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification
/-- Full ORIGINAL closed strips, including every intermediate offset, are
pairwise disjoint outside the prescribed vertex disks. This is derived
from original edge intersection data by compact separation; no disjoint
strip or trimmed-bank certificate is an input. -/
theorem finite_actual_axis_strips_disjoint_outside_vertex_disks
    {ι : Type*} [Fintype ι] (V : Finset ℂ)
    (e : ι → OpenPartialHomeomorph ℂ ℂ)
    (hei : ∀ i,AnalyticOnNhd ℂ (e i).symm (e i).target)
    (d a b : ι → ℝ) (hd : ∀ i,d i ≠ 0)
    (htarget : ∀ i,∀ t ∈ Icc (a i) (b i),inverseAxisOffsetCoord (d i) 0 t ∈ (e i).target)
    (hpair : ∀ i j : ι,i ≠ j →
      (inverseAxisBank (e i) (d i) 0 '' Icc (a i) (b i)) ∩
        (inverseAxisBank (e j) (d j) 0 '' Icc (a j) (b j)) ⊆ (V : Set ℂ))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ η : ℝ,0 < η ∧ ∀ h : ι → ℝ,(∀ i,h i ∈ Icc 0 η) →
      (∀ i,IsCompact (axisClosedStrip (e i) (d i) (a i) (b i) (h i))) ∧
      Pairwise (Disjoint on fun i =>
        axisClosedStrip (e i) (d i) (a i) (b i) (h i) \ (⋃ p ∈ V,closedBall p ρ)) := by
  classical
  let O : Set ℂ := ⋃ p ∈ V,ball p (ρ/2)
  let K := fun i => (inverseAxisBank (e i) (d i) 0 '' Icc (a i) (b i)) \ O
  have hO : IsOpen O := isOpen_biUnion (fun _ _ => isOpen_ball)
  have hc (i : ι) : ContinuousOn (inverseAxisBank (e i) (d i) 0) (Icc (a i) (b i)) :=
    (e i).symm.continuousOn.comp (by unfold inverseAxisOffsetCoord; fun_prop)
      (htarget i)
  have hK (i : ι) : IsCompact (K i) :=
    (isCompact_Icc.image_of_continuousOn (hc i)).diff hO
  have hKd : Pairwise (Disjoint on K) := by
    intro i j hij
    apply disjoint_left.mpr
    intro x hxi hxj
    have hxV := hpair i j hij ⟨hxi.1,hxj.1⟩
    exact hxi.2 (mem_iUnion₂.mpr ⟨x,hxV,mem_ball_self (half_pos hρ)⟩)
  obtain ⟨σ,hσ,hsep⟩ := finite_compact_family_uniform_disjoint_thickenings K hK hKd
  let ε := min σ (ρ/2)
  have hε : 0 < ε := lt_min hσ (half_pos hρ)
  have hex (i : ι) := inverse_axis_parallel_banks_uniform_spherical_control
    (e i) (hei i) (hd i) (htarget i) hε
  choose ηi hηi hcoord hcontrol _hbankdis using hex
  obtain ⟨η,hη,hηle⟩ := finite_positive_family_common_lower_bound ηi hηi
  refine ⟨η,hη,?_⟩
  intro h hh
  have hbound (i : ι) (k : ℝ) (hk : |k| ≤ h i) : |k| ≤ ηi i :=
    hk.trans ((hh i).2.trans (hηle i))
  have hnear (i : ι) {x : ℂ}
      (hx : x ∈ axisClosedStrip (e i) (d i) (a i) (b i) (h i) \ (⋃ p ∈ V,closedBall p ρ)) :
      x ∈ thickening σ (K i) := by
    rcases hx.1 with ⟨⟨k,t⟩,hkt,rfl⟩
    have hdist := ((hcontrol i k (hbound i k (abs_le.mpr hkt.1))).2.2 t hkt.2).2.2.1
    have htK : inverseAxisBank (e i) (d i) 0 t ∈ K i := by
      refine ⟨⟨t,hkt.2,rfl⟩,?_⟩
      intro htO
      obtain ⟨p,hp,htp⟩ := mem_iUnion₂.mp htO
      have hnear : dist (inverseAxisBank (e i) (d i) k t) p < ρ := by
        have htD : dist (inverseAxisBank (e i) (d i) 0 t) p < ρ/2 := htp
        have hkD : dist (inverseAxisBank (e i) (d i) k t) (inverseAxisBank (e i) (d i) 0 t) < ρ/2 :=
          hdist.trans_le (min_le_right _ _)
        have htri := dist_triangle (inverseAxisBank (e i) (d i) k t)
          (inverseAxisBank (e i) (d i) 0 t) p
        linarith
      exact hx.2 (mem_iUnion₂.mpr ⟨p,hp,hnear.le⟩)
    exact mem_thickening_iff.mpr ⟨inverseAxisBank (e i) (d i) 0 t,htK,
      hdist.trans_le (min_le_left _ _)⟩
  refine ⟨fun i => axis_closed_strip_isCompact (e i)
    (fun k hk => hcoord i k (hbound i k hk)),?_⟩
  intro i j hij
  exact (hsep hij).mono (fun _ hx => hnear i hx) (fun _ hx => hnear j hx)
end MCWDClassification
