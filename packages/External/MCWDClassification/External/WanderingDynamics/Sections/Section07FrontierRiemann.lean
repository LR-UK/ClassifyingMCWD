module
/- Retained complete source from WanderingDynamics (local source snapshot), Apache-2.0.
Only module exposure/import paths and Lean compatibility adapted here.
See audit/references/TheoremAEntirePropagationReuse_2026-11-07.json. -/
public import MCWDClassification.External.WanderingDynamics.Sections.Section07FatouBoundary
public import TauCeti.Topology.Continuum
public import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Conformal
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Tactic

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-!
# Connected frontier of a bounded simply connected plane domain

A Riemann map identifies the frontier with the decreasing intersection of
closures of images of annuli approaching the unit circle. Each closure is
compact and connected; compact inner discs exclude missing boundary points,
and open inner discs exclude interior points from the intersection.
-/

open Set Metric Bornology
namespace WanderingDynamics.Paper
set_option autoImplicit false

theorem isConnected_complex_annulus {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    IsConnected {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} := by
  have hs : IsConnected (sphere (0 : ℂ) 1) :=
    isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 (by norm_num)
  have hi : IsConnected (Ioo r 1) := isConnected_Ioo hr1
  have heq : (fun p : ℂ × ℝ => p.2 • p.1) '' (sphere (0 : ℂ) 1 ×ˢ Ioo r 1) =
      {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} := by
    ext z
    constructor
    · rintro ⟨⟨w, t⟩, ⟨hw, ht⟩, rfl⟩
      have hw' : ‖w‖ = 1 := by simpa using hw
      have htpos : 0 < t := lt_of_le_of_lt hr ht.1
      simpa [norm_smul, Real.norm_eq_abs, abs_of_pos htpos, hw'] using ht
    · rintro ⟨hzr, hz1⟩
      have hn : 0 < ‖z‖ := lt_of_le_of_lt hr hzr
      refine ⟨(‖z‖⁻¹ • z, ‖z‖), ⟨?_, ⟨hzr, hz1⟩⟩, ?_⟩
      · simp [ inv_mul_cancel₀ hn.ne']
      · change (‖z‖ : ℝ) • ((‖z‖⁻¹ : ℝ) • z) = z
        rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  rw [← heq]
  exact (hs.prod hi).image _ (continuous_snd.smul continuous_fst).continuousOn


theorem isPreconnected_frontier_of_bounded_disc_chart
    {U : Set ℂ} (hU : IsBounded U)
    (e : OpenPartialHomeomorph ℂ ℂ) (hsource : e.source = U)
    (htarget : e.target = ball (0 : ℂ) 1) : IsPreconnected (frontier U) := by
  let R := {r : ℝ // 0 < r ∧ r < 1}
  let A : R → Set ℂ := fun r => {z | (r : ℝ) < ‖z‖ ∧ ‖z‖ < 1}
  let D : R → Set ℂ := fun r => e.symm '' A r
  have hUo : IsOpen U := hsource ▸ e.open_source
  have htargetSub (r : R) : A r ⊆ e.target := by
    intro z hz
    rw [htarget, mem_ball, dist_zero_right]
    exact hz.2
  have hDsub (r : R) : D r ⊆ U := by
    rintro y ⟨z, hz, rfl⟩
    rw [← hsource]
    exact e.map_target (htargetSub r hz)
  have hclosure : IsCompact (closure U) :=
    isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hU.closure⟩
  have hfrontD (r : R) : frontier U ⊆ closure (D r) := by
    have hball : closedBall (0 : ℂ) r ⊆ e.target := by
      intro z hz
      rw [htarget, mem_ball, dist_zero_right]
      exact lt_of_le_of_lt (by simpa using hz) r.property.2
    have hcore : IsCompact (e.symm '' closedBall (0 : ℂ) r) :=
      (isCompact_closedBall _ _).image_of_continuousOn
        (e.symm.continuousOn.mono hball)
    have hcover : U = (e.symm '' closedBall (0 : ℂ) r) ∪ D r := by
      rw [← hsource, ← e.symm_image_target_eq_source, htarget, ← image_union]
      congr 1
      ext z
      simp only [mem_ball, mem_union, mem_closedBall, dist_zero_right, A, mem_ofPred_eq]
      constructor
      · intro hz
        by_cases hzle : ‖z‖ ≤ (r : ℝ)
        · exact Or.inl hzle
        · exact Or.inr ⟨lt_of_not_ge hzle, hz⟩
      · rintro (hz | hz)
        · exact hz.trans_lt r.property.2
        · exact hz.2
    intro y hy
    have hyc := frontier_subset_closure hy
    rw [hcover, closure_union, hcore.isClosed.closure_eq] at hyc
    rcases hyc with hc | hd
    · have hyU : y ∈ U := by
        obtain ⟨z, hz, rfl⟩ := hc
        rw [← hsource]
        exact e.map_target (hball hz)
      exact False.elim (hy.2 (hUo.interior_eq.symm ▸ hyU))
    · exact hd
  have hEq : frontier U = ⋂ r : R, closure (D r) := by
    apply subset_antisymm
    · exact subset_iInter hfrontD
    · intro y hy
      have h0 : R := ⟨1/2, by norm_num⟩
      have hycl : y ∈ closure U :=
        closure_mono (hDsub h0) (mem_iInter.mp hy h0)
      refine ⟨hycl, ?_⟩
      intro hyi
      have hyU : y ∈ e.source := hsource.symm ▸ interior_subset hyi
      have hyn : ‖e y‖ < 1 := by
        have := e.map_source hyU
        simpa only [htarget, mem_ball, dist_zero_right] using this
      let r : R := ⟨(‖e y‖ + 1)/2, by constructor <;> linarith [norm_nonneg (e y)]⟩
      have hyr : ‖e y‖ < (r : ℝ) := by dsimp [r]; linarith
      have hbsub : ball (0 : ℂ) (r : ℝ) ⊆ e.target := by
        intro z hz
        rw [htarget, mem_ball, dist_zero_right]
        exact (show ‖z‖ < (r : ℝ) by simpa using hz).trans r.property.2
      have hO : IsOpen (e.symm '' ball (0 : ℂ) (r : ℝ)) :=
        e.isOpen_image_symm_of_subset_target isOpen_ball hbsub
      have hyO : y ∈ e.symm '' ball (0 : ℂ) (r : ℝ) :=
        ⟨e y, by simpa using hyr, e.left_inv hyU⟩
      have hdis : D r ⊆ (e.symm '' ball (0 : ℂ) (r : ℝ))ᶜ := by
        rintro z ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
        have hba' : b = a := e.symm.injOn (hbsub hb) (htargetSub r ha) hba
        have hbn : ‖b‖ < (r : ℝ) := by simpa using hb
        have han : (r : ℝ) < ‖a‖ := ha.1
        rw [hba'] at hbn
        exact (not_lt_of_ge hbn.le) han
      exact (closure_minimal hdis hO.isClosed_compl (mem_iInter.mp hy r)) hyO
  rw [hEq]
  let : Nonempty R := ⟨⟨1/2, by norm_num⟩⟩
  apply TauCeti.isPreconnected_iInter_of_directed
  · intro r s
    let t : R := ⟨max (r : ℝ) (s : ℝ),
      lt_of_lt_of_le r.property.1 (le_max_left _ _), max_lt r.property.2 s.property.2⟩
    refine ⟨t, closure_mono (image_mono ?_), closure_mono (image_mono ?_)⟩
    · intro z hz
      exact ⟨lt_of_le_of_lt (le_max_left _ _) hz.1, hz.2⟩
    · intro z hz
      exact ⟨lt_of_le_of_lt (le_max_right _ _) hz.1, hz.2⟩
  · intro r
    exact hclosure.of_isClosed_subset isClosed_closure (closure_mono (hDsub r))
  · intro r
    exact ((isConnected_complex_annulus r.property.1.le r.property.2).isPreconnected.image
      e.symm (e.symm.continuousOn.mono (htargetSub r))).closure


theorem isConnected_frontier_of_bounded_simplyConnected
    {U : Set ℂ} (hUo : IsOpen U) (hUb : IsBounded U)
    (hUc : IsSimplyConnected U) : IsConnected (frontier U) := by
  have hne : U ≠ univ := by
    intro hu
    obtain ⟨R, hR, hbound⟩ := hUb.exists_pos_norm_le
    have hb := hbound ((R + 1 : ℝ) : ℂ) (hu.symm ▸ mem_univ _)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at hb
    linarith
  obtain ⟨e, hs, ht, _⟩ := TauCeti.riemannMapping_openPartialHomeomorph hUo hUc hne
  exact ⟨nonempty_frontier_iff.mpr ⟨hUc.nonempty, hne⟩,
    isPreconnected_frontier_of_bounded_disc_chart hUb e hs ht⟩

end WanderingDynamics.Paper




