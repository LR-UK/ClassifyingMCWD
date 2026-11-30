module
public import MCWDClassification.Prop52EnclosingRingPreimages

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData
variable {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}

/-- The PROVED inverse limit gives one common coordinate ball whose actual
inverse images stay in any prescribed disc neighbourhood of0. -/
theorem exists_common_small_inverse_ball (C : Prop52FullCoordinateData A)
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c) (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n in atTop, ∀ ζ : ℂ, ‖ζ‖ ≤ ρ →
      ζ ∈ (C.planeChart n).target ∧ ‖(C.planeChart n).symm ζ‖ < ε := by
  have h0s : (0 : ℂ) ∈ (retainedPlaneChart A hc).source := by
    rw [retainedPlaneChart_source]
    exact mem_ball_self zero_lt_one
  have h0t : (0 : ℂ) ∈ (retainedPlaneChart A hc).target := by
    simpa only [retainedPlaneChart_zero] using (retainedPlaneChart A hc).map_source h0s
  have hcont := (retainedPlaneChart A hc).continuousAt_symm h0t
  obtain ⟨η, hη, hηcontrol⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  obtain ⟨r, hr, hrball⟩ := Metric.isOpen_iff.mp (retainedPlaneChart A hc).open_target 0 h0t
  let ρ := min (r / 2) (η / 2)
  have hρ : 0 < ρ := lt_min (half_pos hr) (half_pos hη)
  have hρr : ρ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hρη : ρ < η := (min_le_right _ _).trans_lt (half_lt_self hη)
  have hK : closedBall (0 : ℂ) ρ ⊆ (retainedPlaneChart A hc).target := by
    intro w hw
    exact hrball ((mem_closedBall.mp hw).trans_lt hρr)
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [C.compact_retained_image_inverse hc (closedBall 0 ρ)
    (isCompact_closedBall 0 ρ) hK (ε / 2) (half_pos hε)] with n hn
  intro ζ hζ
  have hζK : ζ ∈ closedBall (0 : ℂ) ρ := mem_closedBall_zero_iff.mpr hζ
  refine ⟨hn.1 hζK, ?_⟩
  have h1 := hn.2 ζ hζK
  have h2 := hηcontrol (show dist ζ 0 < η from by simpa only [dist_zero_right] using hζ.trans_lt hρη)
  rw [retainedPlaneChart_inverse_zero, dist_zero_right] at h2
  calc
    ‖(C.planeChart n).symm ζ‖ ≤
        dist ((C.planeChart n).symm ζ) ((retainedPlaneChart A hc).symm ζ) +
          ‖(retainedPlaneChart A hc).symm ζ‖ := by
      simpa only [dist_zero_right] using dist_triangle
        ((C.planeChart n).symm ζ) ((retainedPlaneChart A hc).symm ζ) 0
    _ < ε := by linarith
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

namespace MCWDClassification
/-- A component with a small full ball and a sufficiently small real period
contains a fixed horizontal strip. The integer reduction is Mathlib's existing
Archimedean fundamental interval; no geometric kernel assertion is assumed. -/
theorem prop52_horizontal_strip_of_periodic_ball
    (T : Set ℂ) (ρ t : ℝ) (_hρ : 0 < ρ) (ht : 0 < t) (htρ : t < ρ / 2)
    (hball : ball (0 : ℂ) ρ ⊆ T)
    (hperiod : (fun ζ : ℂ => ζ + (t : ℂ)) '' T = T) :
    {ζ : ℂ | |ζ.im| < ρ / 2} ⊆ T := by
  have hper : Periodic (fun ζ : ℂ => ζ ∈ T) (t : ℂ) := by
    intro ζ
    apply propext
    constructor
    · intro hζ
      have hm : ζ + (t : ℂ) ∈ (fun w : ℂ => w + (t : ℂ)) '' T := hperiod.symm.subset hζ
      obtain ⟨w, hw, heq⟩ := hm
      have hwζ : w = ζ := add_right_cancel heq
      exact hwζ ▸ hw
    · intro hζ
      exact hperiod.subset ⟨ζ, hζ, rfl⟩
  intro ζ hζ
  change |ζ.im| < ρ / 2 at hζ
  obtain ⟨k, hk, _⟩ := existsUnique_sub_zsmul_mem_Ico ht ζ.re 0
  let w : ℂ := ζ - ((k • t : ℝ) : ℂ)
  have hwre : 0 ≤ w.re ∧ w.re < t := by
    simpa only [w, Complex.sub_re, Complex.ofReal_re, zero_add, mem_Ico] using hk
  have hwim : w.im = ζ.im := by simp only [w, Complex.sub_im, Complex.ofReal_im, sub_zero]
  have hwnorm : ‖w‖ < ρ := calc
    ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
    _ < ρ := by rw [abs_of_nonneg hwre.1, hwim]; linarith [hwre.2]
  have hwT := hball (mem_ball_zero_iff.mpr hwnorm)
  have hcast : ((k • t : ℝ) : ℂ) = k • (t : ℂ) := by simp [zsmul_eq_mul]
  have hwT' : ζ - k • (t : ℂ) ∈ T := by simpa only [w, hcast] using hwT
  exact (eq_iff_iff.mp (hper.sub_zsmul_eq k)).mp hwT'
end MCWDClassification


