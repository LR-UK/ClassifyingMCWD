module
public import MCWDClassification.AnnulusCoordinateBoundaryLimit
public import Mathlib.Analysis.Complex.RemovableSingularity

@[expose] public section
open Set Function Filter Metric Topology
noncomputable section
namespace MCWDClassification

/-- Identify the normalized punctured disc with the domain used by the
existing removable-singularity theorem. -/
theorem puncturedDisc_eq_ball_sdiff_zero :
    {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1} = ball (0 : ℂ) 1 \ {0} := by
  ext z
  simp only [mem_ofPred_eq, Set.mem_sdiff, mem_ball, dist_zero_right, mem_singleton_iff,
    norm_pos_iff]
  exact and_comm

/-- The missing point belongs to the closure of the punctured unit disc. -/
theorem zero_mem_closure_puncturedDisc :
    (0 : ℂ) ∈ closure {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1} := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let a : ℝ := min ε 1 / 2
  have ha : 0 < a := div_pos (lt_min hε zero_lt_one) (by norm_num)
  have hae : a < ε := by
    have h := min_le_left ε 1
    dsimp [a]
    linarith
  have ha1 : a < 1 := by
    have h := min_le_right ε 1
    dsimp [a]
    linarith
  refine ⟨(a : ℂ), ?_, ?_⟩
  · change 0 < ‖(a : ℂ)‖ ∧ ‖(a : ℂ)‖ < 1
    simpa [abs_of_pos ha] using And.intro ha ha1
  · simpa [dist_eq_norm, abs_of_pos ha] using hae

/-- A holomorphic coordinate from a punctured disc into a normalized round
annulus has a holomorphic extension across the puncture. Its extension
value is on the target frontier by the inverse-coordinate argument. -/
theorem punctured_annulus_coordinate_extension
    (e : OpenPartialHomeomorph ℂ ℂ) (r : ℝ)
    (hs : e.source = {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1})
    (ht : e.target = {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1})
    (he : DifferentiableOn ℂ e e.source) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧
      EqOn f e e.source ∧ f 0 ∈ frontier e.target := by
  have hsource : e.source = ball (0 : ℂ) 1 \ {0} :=
    hs.trans puncturedDisc_eq_ball_sdiff_zero
  have hb : BddAbove ((norm ∘ e) '' (ball (0 : ℂ) 1 \ {0})) := by
    refine ⟨1, ?_⟩
    rintro y ⟨z, hz, rfl⟩
    have hzsource : z ∈ e.source := hsource.symm ▸ hz
    have hzimage := e.map_source hzsource
    rw [ht] at hzimage
    exact hzimage.2.le
  let f := Function.update (fun z => e z) 0 (limUnder (𝓝[≠] (0 : ℂ)) (fun z => e z))
  have hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
    Complex.differentiableOn_update_limUnder_of_bddAbove
      (ball_mem_nhds (0 : ℂ) zero_lt_one) (hsource ▸ he) hb
  have hfe : EqOn f e e.source := by
    intro z hz
    have hzne : z ≠ 0 := by
      have h := (hsource ▸ hz).2
      simpa only [mem_singleton_iff] using h
    exact Function.update_of_ne hzne _ _
  refine ⟨f, hf, hfe, ?_⟩
  apply coordinate_boundary_limit_mem_frontier e f 0
  · rw [hs]
    exact zero_mem_closure_puncturedDisc
  · rw [hs]
    simp
  · exact (hf.differentiableAt (ball_mem_nhds (0 : ℂ) zero_lt_one)).continuousAt
  · exact hfe

/-- Points on the frontier of a normalized round annulus have one of its
two boundary radii, including the puncture when the inner radius is zero. -/
theorem norm_eq_boundary_radius_of_mem_frontier (r : ℝ) (z : ℂ)
    (hz : z ∈ frontier {w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1}) :
    ‖z‖ = r ∨ ‖z‖ = 1 := by
  have hclosed : IsClosed {w : ℂ | r ≤ ‖w‖ ∧ ‖w‖ ≤ 1} :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hsub : {w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1} ⊆ {w : ℂ | r ≤ ‖w‖ ∧ ‖w‖ ≤ 1} :=
    fun _ h => ⟨h.1.le, h.2.le⟩
  have hb : r ≤ ‖z‖ ∧ ‖z‖ ≤ 1 := closure_minimal hsub hclosed hz.1
  rcases eq_or_lt_of_le hb.1 with he | hlo
  · exact Or.inl he.symm
  rcases eq_or_lt_of_le hb.2 with he | hhi
  · exact Or.inr he
  exfalso
  apply hz.2
  have hopen : IsOpen {w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1} :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  rw [hopen.interior_eq]
  exact ⟨hlo, hhi⟩

end MCWDClassification
