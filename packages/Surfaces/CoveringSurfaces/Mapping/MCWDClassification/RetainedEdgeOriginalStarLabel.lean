module
public import MCWDClassification.AnalyticAxisParallelBanks
public import MCWDClassification.FiniteClosedPartitionConnected
@[expose] public section
noncomputable section
open Set Function Filter Metric
open scoped Topology
namespace MCWDClassification

/-- A half-prefix of a SAME retained global edge chart has ONE unique
original-star label. Compact branch images and connectedness derive the
label; no edge-to-star matching or endpoint-label certificate is assumed. -/
theorem retained_axis_edge_unique_original_star_label
    {ι : Type*} [Fintype ι] (S : Set ℂ) (γ : ι → ℝ → ℂ) (p : ℂ)
    (s : ι → ℝ) (hs : ∀ i,0 < s i)
    (hγc : ∀ i,ContinuousOn (γ i) (Icc 0 (s i)))
    (hγ0 : ∀ i,γ i 0 = p)
    (hpair : ∀ i j,i ≠ j → (γ i '' Icc 0 (s i)) ∩ (γ j '' Icc 0 (s j)) ⊆ {p})
    {r : ℝ} (hr : 0 < r)
    (hcover : S ∩ closedBall p r = ⋃ i,γ i '' Icc 0 (s i))
    (e : OpenPartialHomeomorph ℂ ℂ) (hei : AnalyticOnNhd ℂ e.symm e.target)
    {d a b : ℝ} (hd : d ≠ 0) (hab : a < b)
    (htarget : ∀ t ∈ Icc a b,inverseAxisOffsetCoord d 0 t ∈ e.target)
    (hphysical : inverseAxisBank e d 0 '' Icc a b ⊆ S)
    (hcenter : inverseAxisBank e d 0 a = p) :
    ∃ c : ℝ,a < c ∧ c < b ∧ inverseAxisBank e d 0 '' Icc a c ⊆ ball p r ∧
      ∃! i : ι,inverseAxisBank e d 0 '' Icc a c ⊆ γ i '' Icc 0 (s i) := by
  let β := inverseAxisBank e d 0
  have hβa : AnalyticAt ℝ β a :=
    (inverse_axis_offset_bank_regular e hei hd (htarget a (left_mem_Icc.mpr hab.le))).1
  have hβc : ContinuousOn β (Icc a b) := fun t ht =>
    (inverse_axis_offset_bank_regular e hei hd (htarget t ht)).1.continuousAt.continuousWithinAt
  have hβi : InjOn β (Icc a b) := by
    intro t ht u hu heq
    have he := e.symm.injOn (htarget t ht) (htarget u hu) heq
    have him := congrArg Complex.im he
    simpa only [inverseAxisOffsetCoord_im,mul_right_inj' hd] using him
  have hev : ∀ᶠ t in 𝓝 a,β t ∈ ball p r :=
    hβa.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by simpa [β,hcenter] using hr))
  obtain ⟨ε,hε,hεsmall⟩ := Metric.mem_nhds_iff.mp hev
  let c := a+min ((b-a)/2) (ε/2)
  have hac : a < c := by dsimp [c];exact lt_add_of_pos_right a (lt_min (by linarith) (half_pos hε))
  have hcb : c < b := by
    have hmin := min_le_left ((b-a)/2) (ε/2)
    dsimp [c]
    linarith
  have hsub : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hcb.le
  have hball : β '' Icc a c ⊆ ball p r := by
    rintro _ ⟨t,ht,rfl⟩
    apply hεsmall
    rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
    have hmin := min_le_right ((b-a)/2) (ε/2)
    have htc := ht.2
    dsimp [c] at htc
    linarith
  let D := Ioc a c
  let : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioc
  let : Nonempty D := ⟨⟨c,hac,le_rfl⟩⟩
  let u : D → ℂ := fun t => β t
  have hu : Continuous u :=
    (hβc.mono (show D ⊆ Icc a b from fun t ht => ⟨ht.1.le,ht.2.trans hcb.le⟩)).domRestrict
  let P : ι → Set D := fun i => u ⁻¹' (γ i '' Icc 0 (s i))
  have hclosed (i : ι) : IsClosed (P i) :=
    (isCompact_Icc.image_of_continuousOn (hγc i)).isClosed.preimage hu
  have hnot (t : D) : u t ≠ p := by
    intro hp
    have ht := hβi ⟨t.property.1.le,t.property.2.trans hcb.le⟩
      (left_mem_Icc.mpr hab.le) (hp.trans hcenter.symm)
    exact t.property.1.ne' ht
  have hPpair (i j : ι) (hne : i ≠ j) : Disjoint (P i) (P j) := by
    apply disjoint_left.mpr
    intro t hti htj
    exact hnot t (hpair i j hne ⟨hti,htj⟩)
  have hPcover : (⋃ i,P i) = univ := by
    apply eq_univ_iff_forall.mpr
    intro t
    have ht : (t : ℝ) ∈ Icc a c := ⟨t.property.1.le,t.property.2⟩
    have hmem : u t ∈ S ∩ closedBall p r :=
      ⟨hphysical ⟨t,hsub ht,rfl⟩,ball_subset_closedBall (hball ⟨t,ht,rfl⟩)⟩
    rw [hcover] at hmem
    obtain ⟨i,hi⟩ := mem_iUnion.mp hmem
    exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨i,hiP⟩ := exists_univ_of_finite_disjoint_closed_cover P hclosed hPpair hPcover
  have hlabel : β '' Icc a c ⊆ γ i '' Icc 0 (s i) := by
    rintro _ ⟨t,ht,rfl⟩
    by_cases hta : t = a
    · subst t
      exact ⟨0,⟨le_rfl,(hs i).le⟩,(hγ0 i).trans hcenter.symm⟩
    · have htD : t ∈ D := ⟨lt_of_le_of_ne ht.1 (Ne.symm hta),ht.2⟩
      have hh : (⟨t,htD⟩ : D) ∈ P i := by rw [hiP];trivial
      exact hh
  refine ⟨c,hac,hcb,hball,i,hlabel,?_⟩
  intro j hj
  by_contra hne
  have hci : β c ∈ γ i '' Icc 0 (s i) := hlabel ⟨c,⟨hac.le,le_rfl⟩,rfl⟩
  have hcj : β c ∈ γ j '' Icc 0 (s j) := hj ⟨c,⟨hac.le,le_rfl⟩,rfl⟩
  exact hnot ⟨c,hac,le_rfl⟩ (hpair j i hne ⟨hcj,hci⟩)

/-- Once the literal edge half-prefix label is derived, its zero-bank circle
crossing is EXACTLY the original labelled radial inverse, not a new exit. -/
theorem original_star_crossing_eq_radial_inverse
    {ι : Type*} (γ : ι → ℝ → ℂ) (p : ℂ) (s : ι → ℝ) {r : ℝ}
    (e : ∀ i,Icc (0 : ℝ) (s i) ≃ₜ Icc (0 : ℝ) r)
    (hmono : ∀ i,StrictMonoOn (fun t => ‖γ i t-p‖) (Icc 0 (s i)))
    (hrad : ∀ i ρ,‖γ i ((e i).symm ρ)-p‖ = (ρ : ℝ))
    (i : ι) {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) r) {z : ℂ}
    (hz : z ∈ γ i '' Icc 0 (s i)) (hzsphere : z ∈ sphere p ρ) :
    z = γ i ((e i).symm ⟨ρ,hρ⟩) := by
  obtain ⟨t,ht,rfl⟩ := hz
  have hnorm : ‖γ i t-p‖ = ρ := by simpa only [mem_sphere,dist_eq_norm] using hzsphere
  have heq := (hmono i).injOn ht ((e i).symm ⟨ρ,hρ⟩).property
    (hnorm.trans (hrad i ⟨ρ,hρ⟩).symm)
  exact congrArg (γ i) heq
end MCWDClassification
