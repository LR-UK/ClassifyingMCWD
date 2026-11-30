module
public import MCWDClassification.RetainedRadialVelocityBound
@[expose] public section
noncomputable section
open Set Filter Function Metric
open scoped Topology
namespace MCWDClassification

/-- Every sufficiently small radius has an actual crossing together with a
compact transverse bracket on the ORIGINAL regular analytic branch. -/
theorem analytic_branch_transverse_circle_brackets
    {γ : ℝ → ℂ} {t₀ : ℝ} (hγ : AnalyticAt ℝ γ t₀) (hd : deriv γ t₀ ≠ 0)
    {B : ℝ} (hB : 0 < B) :
    ∃ r R : ℝ,0 < r ∧ r ≤ B ∧ 0 < R ∧
      AnalyticOnNhd ℝ γ (Icc t₀ (t₀+r)) ∧
      StrictMonoOn (fun t => ‖γ t-γ t₀‖) (Icc t₀ (t₀+r)) ∧
      (∀ t ∈ Ioc t₀ (t₀+r),0 < deriv (fun u => ‖γ u-γ t₀‖^2) t) ∧
      ∀ ρ ∈ Ioo 0 R,∃ a t b : ℝ,
        t₀ < a ∧ a < t ∧ t < b ∧ b < t₀+r ∧
        γ t ∈ sphere (γ t₀) ρ ∧
        ‖γ a-γ t₀‖ < ρ ∧ ρ < ‖γ b-γ t₀‖ ∧
        (∀ u ∈ Icc a b,0 < deriv (fun v => ‖γ v-γ t₀‖^2) u) ∧
        ∀ u ∈ Ioo t₀ (t₀+r),γ u ∈ sphere (γ t₀) ρ → u = t := by
  obtain ⟨r,hr,hrB,ha,hm,hpos⟩ := analytic_branch_positive_radial_window hγ hd hB
  let R := ‖γ (t₀+r)-γ t₀‖
  have hR : 0 < R := by
    have hh := hm (left_mem_Icc.mpr (by linarith : t₀ ≤ t₀+r))
      (right_mem_Icc.mpr (by linarith : t₀ ≤ t₀+r)) (by linarith)
    simpa only [sub_self,norm_zero] using hh
  refine ⟨r,R,hr,hrB,hR,ha,hm,fun t ht => (hpos t ht).2,?_⟩
  intro ρ hρ
  have hc : ContinuousOn (fun t => ‖γ t-γ t₀‖) (Icc t₀ (t₀+r)) :=
    (ha.continuousOn.sub continuousOn_const).norm
  have hvals : ρ ∈ Icc ‖γ t₀-γ t₀‖ ‖γ (t₀+r)-γ t₀‖ := by
    simpa only [sub_self,norm_zero] using ⟨hρ.1.le,hρ.2.le⟩
  obtain ⟨t,ht,heq⟩ := intermediate_value_Icc (show t₀ ≤ t₀+r by linarith) hc hvals
  have ht₀ : t₀ < t := lt_of_le_of_ne ht.1 (fun hh => by
    subst t
    simp only [sub_self,norm_zero] at heq
    exact hρ.1.ne heq)
  have htr : t < t₀+r := lt_of_le_of_ne ht.2 (fun hh => by
    have heq' : R = ρ := by simpa only [hh] using heq
    exact hρ.2.ne heq'.symm)
  let a := (t₀+t)/2
  let b := (t+(t₀+r))/2
  have hat : a < t := by dsimp [a];linarith
  have htb : t < b := by dsimp [b];linarith
  have h₀a : t₀ < a := by dsimp [a];linarith
  have hbr : b < t₀+r := by dsimp [b];linarith
  have haI : a ∈ Icc t₀ (t₀+r) := ⟨h₀a.le,(hat.trans htr).le⟩
  have hbI : b ∈ Icc t₀ (t₀+r) := ⟨(ht₀.trans htb).le,hbr.le⟩
  refine ⟨a,t,b,h₀a,hat,htb,hbr,?_,?_,?_,?_,?_⟩
  · simpa only [mem_sphere,dist_eq_norm] using heq
  · simpa only [heq] using hm haI ht hat
  · simpa only [heq] using hm ht hbI htb
  · intro u hu
    exact (hpos u ⟨h₀a.trans_le hu.1,hu.2.trans hbr.le⟩).2
  · intro u hu hs
    apply hm.injOn (Ioo_subset_Icc_self hu) ht
    have heqU : ‖γ u-γ t₀‖ = ρ := by simpa only [mem_sphere,dist_eq_norm] using hs
    exact heqU.trans heq.symm
/-- ONE positive physical radius scale works for a finite labelled family of
actual regular analytic half-branches. Each smaller circle receives derived
compact brackets with positive radial derivative on every branch. -/
theorem finite_analytic_branches_transverse_circle_brackets
    {ι : Type*} [Fintype ι] (γ : ι → ℝ → ℂ) (p : ℂ)
    (hcenter : ∀ i,γ i 0 = p)
    (ha : ∀ i,AnalyticAt ℝ (γ i) 0) (hd : ∀ i,deriv (γ i) 0 ≠ 0)
    (B : ι → ℝ) (hB : ∀ i,0 < B i) {E : ℝ} (hE : 0 < E) :
    ∃ R : ℝ,0 < R ∧ R < E ∧ ∀ ρ ∈ Ioo 0 R,∀ i,∃ a t b : ℝ,
      0 < a ∧ a < t ∧ t < b ∧ b < B i ∧
      γ i t ∈ sphere p ρ ∧ AnalyticOnNhd ℝ (γ i) (Icc a b) ∧
      ‖γ i a-p‖ < ρ ∧ ρ < ‖γ i b-p‖ ∧
      (∀ u ∈ Icc a b,0 < deriv (fun v => ‖γ i v-p‖^2) u) ∧
      ∀ u ∈ Ioo a b,γ i u ∈ sphere p ρ → u = t := by
  classical
  have hlocal (i : ι) := analytic_branch_transverse_circle_brackets (ha i) (hd i) (hB i)
  choose r R hr hrB hR hga hm hpos hhit using hlocal
  have hnear : ∀ᶠ x : ℝ in 𝓝 0,x < E ∧ ∀ i,x < R i := by
    exact (show ∀ᶠ x : ℝ in 𝓝 0,x < E from isOpen_Iio.mem_nhds hE).and
      (Filter.eventually_all.mpr (fun i => isOpen_Iio.mem_nhds (hR i)))
  obtain ⟨ε,hε,hεsmall⟩ := Metric.mem_nhds_iff.mp hnear
  have hsmall : ε/2 < E ∧ ∀ i,ε/2 < R i := by
    apply hεsmall
    simpa only [mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos hε)] using half_lt_self hε
  refine ⟨ε/2,half_pos hε,hsmall.1,?_⟩
  intro ρ hρ i
  obtain ⟨a,t,b,h₀a,hat,htb,hbr,hts,hla,hlb,hpd,hu⟩ :=
    hhit i ρ ⟨hρ.1,hρ.2.trans (hsmall.2 i)⟩
  have habsub : Icc a b ⊆ Icc 0 (0+r i) := by
    intro u huu
    exact ⟨h₀a.le.trans huu.1,huu.2.trans hbr.le⟩
  refine ⟨a,t,b,h₀a,hat,htb,?_,?_,(hga i).mono habsub,?_,?_,?_,?_⟩
  · simpa only [zero_add] using hbr.trans_le (show 0+r i ≤ B i by simpa using hrB i)
  · simpa only [hcenter i] using hts
  · simpa only [hcenter i] using hla
  · simpa only [hcenter i] using hlb
  · simpa only [hcenter i] using hpd
  · intro u huu hus
    apply hu u ⟨h₀a.trans huu.1,huu.2.trans hbr⟩
    simpa only [hcenter i] using hus
end MCWDClassification
