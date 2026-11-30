module
public import MCWDClassification.AnnulusBoundaryPermutation
public import MCWDClassification.HarmonicBoundaryUniqueness

@[expose] public section
open Set Filter Topology InnerProductSpace
open RiemannDynamics
noncomputable section
namespace MCWDClassification

/-- A uniform radial limit gives the same limit at each point of the circle. -/
theorem annulus_radial_limit_at_boundary
    (e : OpenPartialHomeomorph ℂ ℂ) (q t : ℝ) (f : ℂ → ℝ)
    (hlim : Tendsto f (annulusRadialApproach e q) (𝓝 t))
    (x : ℂ) (hx : ‖x‖ = q) : Tendsto f (𝓝[e.source] x) (𝓝 t) := by
  apply hlim.mono_left
  refine le_inf (tendsto_iff_comap.mp ?_) inf_le_right
  have hn : Tendsto (fun z : ℂ => ‖z‖) (𝓝[e.source] x) (𝓝 ‖x‖) :=
    continuous_norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact hx ▸ hn

/-- The logarithmic norm of a nonvanishing holomorphic annulus coordinate
is the radial harmonic function fixed by its two boundary radii. -/
theorem annulus_coordinate_log_norm_formula
    (e : OpenPartialHomeomorph ℂ ℂ) (r a b : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (ha : 0 < a) (hb : 0 < b)
    (hs : e.source = {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1})
    (he : DifferentiableOn ℂ e e.source)
    (hne : ∀ z ∈ e.source, e z ≠ 0)
    (hinner : Tendsto (fun z => ‖e z‖) (annulusRadialApproach e r) (𝓝 a))
    (houter : Tendsto (fun z => ‖e z‖) (annulusRadialApproach e 1) (𝓝 b)) :
    ∀ z ∈ e.source, Real.log ‖e z‖ =
      (Real.log a - Real.log b) / Real.log r * Real.log ‖z‖ + Real.log b := by
  let A := (Real.log a - Real.log b) / Real.log r
  let B := Real.log b
  have hlogr : Real.log r ≠ 0 := ne_of_lt (Real.log_neg hr hr1)
  have hval : A * Real.log r + B = Real.log a := by
    dsimp [A, B]
    rw [div_mul_cancel₀ _ hlogr]
    ring
  have hu : MHarmonicOn (fun z => Real.log ‖e z‖)
      {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} := by
    intro z hz
    have hzs : z ∈ e.source := hs.symm ▸ hz
    change HarmonicAt (fun z => Real.log ‖e z‖) z
    exact (he.analyticAt (e.open_source.mem_nhds hzs)).harmonicAt_log_norm (hne z hzs)
  have hv : MHarmonicOn (fun z : ℂ => A * Real.log ‖z‖ + B)
      {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} := by
    intro z hz
    change HarmonicAt (fun z : ℂ => A * Real.log ‖z‖ + B) z
    have hnz : z ≠ 0 := norm_pos_iff.mp (hr.trans hz.1)
    have hh := (analyticAt_id (𝕜 := ℂ) (z := z)).harmonicAt_log_norm hnz
    simpa only [Pi.add_def, Pi.smul_def, smul_eq_mul, id_eq] using (hh.const_smul (c := A)).add (harmonicAt_const B)
  have hdiff : ∀ x : ℂ, ‖x‖ = r ∨ ‖x‖ = 1 →
      Tendsto (fun z : ℂ => Real.log ‖e z‖ - (A * Real.log ‖z‖ + B))
        (𝓝[{z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1}] x) (𝓝 0) := by
    intro x hx
    rw [← hs]
    have hn : Tendsto (fun z : ℂ => ‖z‖) (𝓝[e.source] x) (𝓝 ‖x‖) :=
      continuous_norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rcases hx with hx | hx
    · have heN := annulus_radial_limit_at_boundary e r a _ hinner x hx
      have heL := (Real.continuousAt_log (ne_of_gt ha)).tendsto.comp heN
      have hnL := (Real.continuousAt_log (ne_of_gt hr)).tendsto.comp (hx ▸ hn)
      have hvL := ((tendsto_const_nhds (x := A)).mul hnL).add_const B
      have hvL' : Tendsto (fun z : ℂ => A * Real.log ‖z‖ + B)
          (𝓝[e.source] x) (𝓝 (Real.log a)) := by
        simpa only [Function.comp_def, hval] using hvL
      simpa only [Function.comp_def, sub_self] using heL.sub hvL'
    · have heN := annulus_radial_limit_at_boundary e 1 b _ houter x hx
      have heL := (Real.continuousAt_log (ne_of_gt hb)).tendsto.comp heN
      have hnL := (Real.continuousAt_log (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto.comp (hx ▸ hn)
      have hvL := ((tendsto_const_nhds (x := A)).mul hnL).add_const B
      have hvL' : Tendsto (fun z : ℂ => A * Real.log ‖z‖ + B)
          (𝓝[e.source] x) (𝓝 (Real.log b)) := by
        simpa only [Function.comp_def, Real.log_one, mul_zero, zero_add, B] using hvL
      simpa only [Function.comp_def, sub_self] using heL.sub hvL'
  have heq := harmonic_eq_on_round_annulus_of_difference_limits r hr _ _ hu hv hdiff
  intro z hz
  exact heq (hs ▸ hz)


/-- The two logarithmic norm formulas for a holomorphic coordinate between
positive-radius round annuli, according to its permutation of the ends. -/
theorem annulus_coordinate_log_norm_alternatives
    (e : OpenPartialHomeomorph ℂ ℂ) (r s : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (hs0 : 0 < s) (hs1 : s < 1)
    (hs : e.source = {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1})
    (ht : e.target = {z : ℂ | s < ‖z‖ ∧ ‖z‖ < 1})
    (he : DifferentiableOn ℂ e e.source) :
    (∀ z ∈ e.source, Real.log ‖e z‖ = Real.log s / Real.log r * Real.log ‖z‖) ∨
    (∀ z ∈ e.source, Real.log ‖e z‖ =
      Real.log s - Real.log s / Real.log r * Real.log ‖z‖) := by
  have hne : ∀ z ∈ e.source, e z ≠ 0 := by
    intro z hz
    have h := e.map_source hz
    rw [ht] at h
    exact norm_pos_iff.mp (hs0.trans h.1)
  rcases annulus_coordinate_boundary_permutation e r s hr hr1 hs0 hs1 hs ht
      with ⟨hi, ho⟩ | ⟨hi, ho⟩
  · left
    have h := annulus_coordinate_log_norm_formula e r s 1 hr hr1 hs0 zero_lt_one
      hs he hne hi ho
    intro z hz
    simpa only [Real.log_one, sub_zero, add_zero] using h z hz
  · right
    have h := annulus_coordinate_log_norm_formula e r 1 s hr hr1 zero_lt_one hs0
      hs he hne hi ho
    intro z hz
    rw [h z hz, Real.log_one]
    ring

end MCWDClassification
