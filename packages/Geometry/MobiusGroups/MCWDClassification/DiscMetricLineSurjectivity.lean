module
public import MCWDClassification.DiscMetricLineOrder
public import Mathlib.Topology.Connected.Clopen

@[expose] public section
open Set Metric Topology
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- A continuous strictly increasing real function has open range. -/
theorem continuous_strictMono_open_range (f : ℝ → ℝ) (hc : Continuous f) (hm : StrictMono f) :
    IsOpen (Set.range f) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨t, rfl⟩
  apply Filter.mem_of_superset (Ioo_mem_nhds (hm (by linarith : t - 1 < t))
    (hm (by linarith : t < t + 1)))
  intro y hy
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc (by linarith : t - 1 ≤ t + 1)
    hc.continuousOn ⟨hy.1.le, hy.2.le⟩
  exact ⟨s, hs⟩

/-- Scalar parameters for a nonzero direction inside the unit disc. -/
theorem real_mul_mem_disc_iff (w : ℂ) (hw : w ≠ 0) (s : ℝ) :
    (s : ℂ) * w ∈ unitDisc ↔ s ∈ Ioo (-‖w‖⁻¹) ‖w‖⁻¹ := by
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  change (s : ℂ) * w ∈ ball (0 : ℂ) 1 ↔ _
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    ← lt_div_iff₀ hn, one_div, abs_lt]
  rfl

/-- A complete metric line through zero covers every point of its Euclidean
diameter. Its scalar range is both open and relatively closed in that diameter. -/
theorem disc_line_scalar_surjective (g : ℝ → unitDisc)
    (hg : ∀ s t, RiemannDynamics.hyperbolicDistDisk (g s : ℂ) (g t : ℂ) = dist s t)
    (hzero : (g 0 : ℂ) = 0) (s : ℝ)
    (hs : (s : ℂ) * (g 1 : ℂ) ∈ unitDisc) :
    ∃ t : ℝ, (g t : ℂ) = (s : ℂ) * (g 1 : ℂ) := by
  let w : ℂ := g 1
  have hw : w ≠ 0 := by
    intro hw
    have h := hg 1 0
    change (g 1 : ℂ) = 0 at hw
    rw [hw, hzero, RiemannDynamics.hyperbolicDistDisk_self] at h
    norm_num [Real.dist_eq] at h
  let I : Set ℝ := Ioo (-‖w‖⁻¹) ‖w‖⁻¹
  let j : I → unitDisc := fun r => ⟨(r.val : ℂ) * w,
    (real_mul_mem_disc_iff w hw r.val).mpr r.property⟩
  have hj : Continuous j := by
    apply Continuous.subtype_mk
    exact (Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const
  let S : Set I := j ⁻¹' Set.range g
  have hclosed : IsClosed S := (disc_line_isClosedEmbedding g hg).isClosed_range.preimage hj
  have hS : S = (fun r : I => r.val) ⁻¹' Set.range (discLineCoordinate g) := by
    ext r
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have hm : (discLineCoordinate g t : ℂ) * w = (r.val : ℂ) * w :=
        (discLineCoordinate_spec g hg hzero t).symm.trans (congrArg (fun z : unitDisc => (z : ℂ)) ht)
      exact Complex.ofReal_injective (mul_right_cancel₀ hw hm)
    · rintro ⟨t, ht⟩
      refine ⟨t, Subtype.ext ?_⟩
      change (g t : ℂ) = (r.val : ℂ) * w
      rw [discLineCoordinate_spec g hg hzero t, ht]
  have hopen : IsOpen S := by
    rw [hS]
    exact (continuous_strictMono_open_range _ (discLineCoordinate_continuous g hg)
      (discLineCoordinate_strictMono g hg hzero)).preimage continuous_subtype_val
  let : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have hnonempty : S.Nonempty := by
    have hz : (0 : ℝ) ∈ I := by
      change -‖w‖⁻¹ < 0 ∧ 0 < ‖w‖⁻¹
      have hp : 0 < ‖w‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hw)
      constructor <;> linarith
    refine ⟨⟨0, hz⟩, 0, Subtype.ext ?_⟩
    simpa [j] using hzero
  have hall : S = univ := (show IsClopen S from ⟨hclosed, hopen⟩).eq_univ hnonempty
  let r : I := ⟨s, (real_mul_mem_disc_iff w hw s).mp hs⟩
  have hr : r ∈ S := by rw [hall]; trivial
  obtain ⟨t, ht⟩ := hr
  exact ⟨t, congrArg (fun z : unitDisc => (z : ℂ)) ht⟩

end MCWDClassification
