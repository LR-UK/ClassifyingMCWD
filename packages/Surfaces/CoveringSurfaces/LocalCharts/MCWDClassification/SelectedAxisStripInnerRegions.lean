module
public import MCWDClassification.ActualAxisClosedStrips
public import MCWDClassification.FiniteVertexDisjointDisks
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification

/-- Only selected relative edges and selected frontier vertices occur. -/
def selectedAxisObstacle {ι : Type*} (V : Finset ℂ)
    (e : ι → OpenPartialHomeomorph ℂ ℂ) (d a b : ι → ℝ) (ε h : ℝ) : Set ℂ :=
  (⋃ p ∈ V,closedBall p ε) ∪ ⋃ i,axisClosedStrip (e i) (d i) (a i) (b i) h

/-- Actual finite original-chart strips and selected frontier disks give
inner open regions with relative closure INSIDE W. Their entire removed
set lies in a derived epsilon-neighbourhood of the TRUE frontier. -/
theorem exists_selected_axis_strip_inner_regions
    {ι : Type*} [Fintype ι] {Ω W : Set ℂ} (hW : IsOpen W)
    (V : Finset ℂ) (hV : (V : Set ℂ) ⊆ frontier W)
    (e : ι → OpenPartialHomeomorph ℂ ℂ)
    (hei : ∀ i,AnalyticOnNhd ℂ (e i).symm (e i).target)
    (d a b : ι → ℝ) (hd : ∀ i,d i ≠ 0) (hab : ∀ i,a i < b i)
    (htarget : ∀ i,∀ t ∈ Icc (a i) (b i),inverseAxisOffsetCoord (d i) 0 t ∈ (e i).target)
    (hfront : ∀ i,inverseAxisBank (e i) (d i) 0 '' Ioo (a i) (b i) ⊆ frontier W)
    (hcover : frontier W ∩ Ω ⊆ (V : Set ℂ) ∪ ⋃ i,inverseAxisBank (e i) (d i) 0 '' Ioo (a i) (b i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ,0 < η ∧ ∀ h ∈ Ioc 0 η,
      let K := selectedAxisObstacle V e d a b ε h
      IsCompact K ∧ frontier W ∩ Ω ⊆ interior K ∧ K ⊆ cthickening ε (frontier W) ∧
        IsOpen (W \ K) ∧ closure (W \ K) ∩ Ω ⊆ W := by
  classical
  have hfull (i : ι) : inverseAxisBank (e i) (d i) 0 '' Icc (a i) (b i) ⊆ frontier W := by
    have hc : ContinuousOn (inverseAxisBank (e i) (d i) 0) (closure (Ioo (a i) (b i))) := by
      rw [closure_Ioo (hab i).ne]
      have ha : AnalyticOnNhd ℝ (inverseAxisBank (e i) (d i) 0) (Icc (a i) (b i)) :=
        fun t ht => (inverse_axis_offset_bank_regular (e i) (hei i) (hd i) (htarget i t ht)).1
      exact ha.continuousOn
    have hh := hc.image_closure
    rw [closure_Ioo (hab i).ne] at hh
    exact hh.trans (closure_minimal (hfront i) isClosed_frontier)
  choose η hη hstrips using fun i => exists_actual_axis_closed_strips (e i) (hei i) (hd i) (htarget i) hε
  obtain ⟨η₀,hη₀,hηle⟩ := finite_positive_family_common_lower_bound η hη
  refine ⟨η₀,hη₀,?_⟩
  intro h hh
  let K := selectedAxisObstacle V e d a b ε h
  have hs (i : ι) := hstrips i h ⟨hh.1,hh.2.trans (hηle i)⟩
  have hK : IsCompact K :=
    (V.isCompact_biUnion (fun p _ => isCompact_closedBall p ε)).union (isCompact_iUnion (fun i => (hs i).1))
  have hcov : frontier W ∩ Ω ⊆ interior K := by
    intro z hz
    rcases hcover hz with hzV | hzarc
    · apply interior_mono (show closedBall z ε ⊆ K from fun y hy => Or.inl (mem_iUnion₂.mpr ⟨z,hzV,hy⟩))
      exact interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self hε)
    · obtain ⟨i,hzi⟩ := mem_iUnion.mp hzarc
      exact interior_mono (show axisClosedStrip (e i) (d i) (a i) (b i) h ⊆ K from
        fun y hy => Or.inr (mem_iUnion.mpr ⟨i,hy⟩)) ((hs i).2.1 hzi)
  have hnear : K ⊆ cthickening ε (frontier W) := by
    intro z hz
    rcases hz with hz | hz
    · obtain ⟨p,hp,hzp⟩ := mem_iUnion₂.mp hz
      exact mem_cthickening_of_dist_le z p ε (frontier W) (hV hp) (mem_closedBall.mp hzp)
    · obtain ⟨i,hzi⟩ := mem_iUnion.mp hz
      exact cthickening_subset_of_subset ε (hfull i) ((hs i).2.2 hzi)
  refine ⟨hK,hcov,hnear,hW.sdiff hK.isClosed,?_⟩
  intro z hz
  by_contra hzW
  have hzclW : z ∈ closure W := closure_mono sdiff_subset hz.1
  have hzfr : z ∈ frontier W := hW.frontier_eq.symm ▸ ⟨hzclW,hzW⟩
  have hzint := hcov ⟨hzfr,hz.2⟩
  have hav : W \ K ⊆ (interior K)ᶜ := fun _ hx hi => hx.2 (interior_subset hi)
  exact (closure_minimal hav isOpen_interior.isClosed_compl hz.1) hzint
end MCWDClassification
