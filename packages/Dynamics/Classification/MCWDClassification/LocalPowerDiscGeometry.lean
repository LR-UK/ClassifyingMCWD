module
public import MCWDClassification.HolomorphicLocalPower
public import MCWDClassification.ClosedTopologicalDiscs
public import TauCeti.Topology.JordanCurve.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage

@[expose] public section
open Set Metric Function
noncomputable section
namespace MCWDClassification

/-- A round disc contained in a local coordinate target pulls back to an
actual closed topological disc, with the expected open interior and Jordan
frontier. All sets are subsets of the original plane. -/
theorem partial_coordinate_disc_geometry
    (e : OpenPartialHomeomorph ℂ ℂ) {r : ℝ} (hr : 0 < r)
    (hT : closedBall (0 : ℂ) r ⊆ e.target) :
    IsClosedTopologicalDisc (e.symm '' closedBall (0 : ℂ) r) ∧
    IsOpen (e.symm '' ball (0 : ℂ) r) ∧
    IsConnected (e.symm '' ball (0 : ℂ) r) ∧
    closure (e.symm '' ball (0 : ℂ) r) = e.symm '' closedBall (0 : ℂ) r ∧
    frontier (e.symm '' ball (0 : ℂ) r) = e.symm '' sphere (0 : ℂ) r ∧
    TauCeti.IsJordanCurve (e.symm '' sphere (0 : ℂ) r) := by
  have hB : ball (0 : ℂ) r ⊆ e.target := ball_subset_closedBall.trans hT
  have hS : sphere (0 : ℂ) r ⊆ e.target := sphere_subset_closedBall.trans hT
  have hD : IsClosedTopologicalDisc (e.symm '' closedBall (0 : ℂ) r) :=
    (show IsClosedTopologicalDisc (closedBall (0 : ℂ) r) from
      ⟨r, hr, ⟨Homeomorph.refl _⟩⟩).image e.symm
      (e.continuousOn_symm.mono hT) (e.symm.injOn.mono hT)
  have hO : IsOpen (e.symm '' ball (0 : ℂ) r) :=
    e.isOpen_image_symm_of_subset_target isOpen_ball hB
  have hC : closure (e.symm '' ball (0 : ℂ) r) = e.symm '' closedBall (0 : ℂ) r := by
    apply Subset.antisymm
    · exact closure_minimal (image_mono ball_subset_closedBall) hD.isCompact.isClosed
    · have hc : ContinuousOn e.symm (closure (ball (0 : ℂ) r)) := by
        rw [closure_ball _ hr.ne']
        exact e.continuousOn_symm.mono hT
      simpa only [closure_ball _ hr.ne'] using hc.image_closure
  have hF : frontier (e.symm '' ball (0 : ℂ) r) = e.symm '' sphere (0 : ℂ) r := by
    rw [hO.frontier_eq, hC, ← (e.symm.injOn.mono hT).image_sdiff_subset
      (ball_subset_closedBall : ball (0 : ℂ) r ⊆ closedBall (0 : ℂ) r)]
    congr 1
    ext z
    simp only [mem_sdiff, mem_closedBall, mem_ball, mem_sphere, not_lt]
    exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩
  exact ⟨hD, hO, (convex_ball (0 : ℂ) r).isConnected
    ⟨0, mem_ball_self hr⟩ |>.image e.symm (e.continuousOn_symm.mono hB), hC, hF,
    (TauCeti.isJordanCurve_sphere 0 hr).image
      (e.continuousOn_symm.mono hS) (e.symm.injOn.mono hS)⟩

/-- The open coordinate disc is exactly the ambient interior of its
closed disc, not merely an open dense subset of it. -/
theorem partial_coordinate_disc_interior
    (e : OpenPartialHomeomorph ℂ ℂ) {r : ℝ} (hr : 0 < r)
    (hT : closedBall (0 : ℂ) r ⊆ e.target) :
    interior (e.symm '' closedBall (0 : ℂ) r) = e.symm '' ball (0 : ℂ) r := by
  have hD : e.symm '' closedBall (0 : ℂ) r ⊆ e.source := by
    rintro z ⟨w, hw, rfl⟩
    exact e.map_target (hT hw)
  have hI : e.IsImage (e.symm '' closedBall (0 : ℂ) r) (closedBall (0 : ℂ) r) := by
    intro z hz
    rw [e.symm_image_eq_source_inter_preimage hT]
    exact ⟨fun h => ⟨hz, h⟩, fun h => h.2⟩
  have H := hI.interior.symm_image_eq
  rw [interior_closedBall _ hr.ne', inter_eq_self_of_subset_right
    (ball_subset_closedBall.trans hT), inter_eq_self_of_subset_right
    (interior_subset.trans hD)] at H
  exact H.symm

/-- A power coordinate identifies preimages of all sufficiently small
round discs, their interiors and their boundary circles. The common target
radius is free to shrink, which allows assembly across a finite fibre. -/
theorem local_power_disc_models
    (f : ℂ → ℂ) (c : ℂ) (n : ℕ) (e : OpenPartialHomeomorph ℂ ℂ)
    (hn : 0 < n) (hc : c ∈ e.source) (hec : e c = 0)
    (heq : ∀ z ∈ e.source, f z = f c + (e z) ^ n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      ∃ ρ : ℝ, 0 < ρ ∧ ρ ^ n = ε ∧ closedBall (0 : ℂ) ρ ⊆ e.target ∧
        e.source ∩ f ⁻¹' closedBall (f c) ε = e.symm '' closedBall (0 : ℂ) ρ ∧
        e.source ∩ f ⁻¹' ball (f c) ε = e.symm '' ball (0 : ℂ) ρ ∧
        e.source ∩ f ⁻¹' sphere (f c) ε = e.symm '' sphere (0 : ℂ) ρ := by
  have hzero : (0 : ℂ) ∈ e.target := hec ▸ e.map_source hc
  obtain ⟨s, hs, hsT⟩ := Metric.isOpen_iff.mp e.open_target 0 hzero
  refine ⟨(s / 2) ^ n, pow_pos (by positivity) n, ?_⟩
  intro ε hε hεδ
  let ρ : ℝ := ε ^ ((n : ℝ)⁻¹)
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hε _
  have hpow : ρ ^ n = ε := Real.rpow_inv_natCast_pow hε.le hn.ne'
  have hρs : ρ ≤ s / 2 := (pow_le_pow_iff_left₀ hρ.le (by positivity) hn.ne').mp
    (hpow ▸ hεδ)
  have hT : closedBall (0 : ℂ) ρ ⊆ e.target := fun z hz =>
    hsT ((mem_closedBall.mp hz).trans_lt (hρs.trans_lt (by linarith)))
  have hnorm (z : ℂ) (hz : z ∈ e.source) : ‖f z - f c‖ = ‖e z‖ ^ n := by
    rw [heq z hz, add_sub_cancel_left, norm_pow]
  have hD : e.source ∩ f ⁻¹' closedBall (f c) ε = e.symm '' closedBall (0 : ℂ) ρ := by
    rw [e.symm_image_eq_source_inter_preimage hT]
    ext z
    by_cases hz : z ∈ e.source
    · simp only [mem_inter_iff, hz, true_and, mem_preimage, mem_closedBall, dist_eq_norm, sub_zero, hnorm z hz, ← hpow]
      exact pow_le_pow_iff_left₀ (norm_nonneg _) hρ.le hn.ne'
    · simp [hz]
  have hB : e.source ∩ f ⁻¹' ball (f c) ε = e.symm '' ball (0 : ℂ) ρ := by
    rw [e.symm_image_eq_source_inter_preimage (ball_subset_closedBall.trans hT)]
    ext z
    by_cases hz : z ∈ e.source
    · simp only [mem_inter_iff, hz, true_and, mem_preimage, mem_ball, dist_eq_norm, sub_zero, hnorm z hz, ← hpow]
      exact pow_lt_pow_iff_left₀ (norm_nonneg _) hρ.le hn.ne'
    · simp [hz]
  have hS : e.source ∩ f ⁻¹' sphere (f c) ε = e.symm '' sphere (0 : ℂ) ρ := by
    rw [e.symm_image_eq_source_inter_preimage (sphere_subset_closedBall.trans hT)]
    ext z
    by_cases hz : z ∈ e.source
    · simp only [mem_inter_iff, hz, true_and, mem_preimage, mem_sphere, dist_eq_norm, sub_zero, hnorm z hz, ← hpow]
      exact pow_left_inj₀ (norm_nonneg _) hρ.le hn.ne'
    · simp [hz]
  exact ⟨ρ, hρ, hpow, hT, hD, hB, hS⟩

end MCWDClassification