module
public import MCWDClassification.HolomorphicLocalPower
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.MetricSpace.ProperSpace.Real

@[expose] public section
open Set Metric
noncomputable section
namespace MCWDClassification

/-- A local power coordinate describes the entire small closed-disc
preimage once that preimage has been confined to the coordinate chart.
This is the closed topological disc needed at a new critical value. -/
theorem local_power_closed_preimage_disc
    (f : ℂ → ℂ) (c : ℂ) (n : ℕ) (e : OpenPartialHomeomorph ℂ ℂ)
    (hn : 0 < n) (hc : c ∈ e.source) (hec : e c = 0)
    (heD : e.source ⊆ ball (0 : ℂ) 1)
    (heq : ∀ z ∈ e.source, f z = f c + (e z) ^ n)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hcontrol : ball (0 : ℂ) 1 ∩ f ⁻¹' closedBall (f c) δ ⊆ e.source) :
    ∃ ε ρ : ℝ, 0 < ε ∧ ε < η ∧ 0 < ρ ∧
      Nonempty (closedBall (0 : ℂ) ρ ≃ₜ
        ↥(ball (0 : ℂ) 1 ∩ f ⁻¹' closedBall (f c) ε)) := by
  have hzero : (0 : ℂ) ∈ e.target := hec ▸ e.map_source hc
  obtain ⟨s, hs, hsT⟩ := Metric.isOpen_iff.mp e.open_target 0 hzero
  have hmin : 0 < min s (min 1 (min δ η)) := by positivity
  obtain ⟨ρ, hρ, hρbound⟩ := exists_between hmin
  have hρs : ρ < s := lt_of_lt_of_le hρbound (min_le_left _ _)
  have hρ1 : ρ < 1 := lt_of_lt_of_le hρbound
    ((min_le_right _ _).trans (min_le_left _ _))
  have hρδ : ρ < δ := lt_of_lt_of_le hρbound
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρη : ρ < η := lt_of_lt_of_le hρbound
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hpowρ : ρ ^ n ≤ ρ := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [pow_succ]
    exact mul_le_of_le_one_left hρ.le (pow_le_one₀ hρ.le hρ1.le)
  have hρT : closedBall (0 : ℂ) ρ ⊆ e.target :=
    fun z hz => hsT ((mem_closedBall.mp hz).trans_lt hρs)
  let A := ball (0 : ℂ) 1 ∩ f ⁻¹' closedBall (f c) (ρ ^ n)
  have hAeq : A = e.symm '' closedBall (0 : ℂ) ρ := by
    ext z
    constructor
    · rintro ⟨hzD, hzf⟩
      have hzE : z ∈ e.source := hcontrol
        ⟨hzD, closedBall_subset_closedBall (hpowρ.trans hρδ.le) hzf⟩
      have hnorm : ‖e z‖ ^ n ≤ ρ ^ n := by
        have h := mem_closedBall.mp hzf
        rw [dist_eq_norm, heq z hzE, add_sub_cancel_left, norm_pow] at h
        exact h
      have hzρ : e z ∈ closedBall (0 : ℂ) ρ := mem_closedBall_zero_iff.mpr
        ((pow_le_pow_iff_left₀ (norm_nonneg _) hρ.le hn.ne').mp hnorm)
      exact ⟨e z, hzρ, e.left_inv hzE⟩
    · rintro ⟨w, hw, rfl⟩
      have hwT := hρT hw
      have hwE := e.map_target hwT
      refine ⟨heD hwE, ?_⟩
      rw [mem_preimage, mem_closedBall, dist_eq_norm, heq _ hwE,
        e.right_inv hwT, add_sub_cancel_left, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hw) n
  let F : closedBall (0 : ℂ) ρ → ℂ := fun z => e.symm z
  have hF : Continuous F := (e.continuousOn_symm.mono hρT).domRestrict
  have hi : Function.Injective F := by
    intro x y h
    exact Subtype.ext (e.symm.injOn (hρT x.property) (hρT y.property) h)
  have hrange : range F = A := by
    rw [hAeq]
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  let : CompactSpace (closedBall (0 : ℂ) ρ) := isCompact_iff_compactSpace.mp
    (isCompact_closedBall _ _)
  refine ⟨ρ ^ n, ρ, pow_pos hρ n, hpowρ.trans_lt hρη, hρ, ?_⟩
  exact ⟨(hF.isClosedEmbedding hi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)⟩

end MCWDClassification
