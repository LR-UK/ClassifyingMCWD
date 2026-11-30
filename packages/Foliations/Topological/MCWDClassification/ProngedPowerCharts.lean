module
public import MCWDClassification.HarmonicLevelTopology
public import MCWDClassification.ProngedPowerLevels
public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! # Exact pronged charts for local harmonic levels

Source: source/MCWD.pdf, the singular-foliation preliminaries and Section 4.
The existing holomorphic power normal form is rescaled to the literal
square-based pronged model. The chart sends its base point to zero and
carries every local level plaque exactly onto a model leaf.
-/
@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace MCWDClassification
namespace ProngedModels

theorem norm_lt_two_of_mem_prongDomain_even
    {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : z ∈ prongDomain (2 * n)) :
    ‖z‖ < 2 := by
  have hzQ : z ^ n ∈ modelSquare := by rwa [prongDomain_even] at hz
  have hpow : ‖z‖ ^ n < 2 := by
    rw [← norm_pow]
    apply lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _)
    change |(z ^ n).re| < 1 ∧ |(z ^ n).im| < 1 at hzQ
    linarith [hzQ.1, hzQ.2]
  by_contra h
  have hnorm : 2 ≤ ‖z‖ := le_of_not_gt h
  have hself := le_self_pow₀ (show (1 : ℝ) ≤ ‖z‖ by linarith) (Nat.ne_of_gt hn)
  linarith

end ProngedModels

/-- Rescale a local power coordinate inside a prescribed neighbourhood. -/
theorem normalise_power_coordinate_within
    (f : ℂ → ℂ) (x : ℂ) (n : ℕ) (E₀ : OpenPartialHomeomorph ℂ ℂ)
    (hn : 0 < n) (hxE₀ : x ∈ E₀.source) (hE₀0 : E₀ x = 0)
    (hp₀ : ∀ z ∈ E₀.source, f z = f x + (E₀ z) ^ n)
    (U : Set ℂ) (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ (e : OpenPartialHomeomorph ℂ ℂ) (r : ℝ),
      0 < r ∧ x ∈ e.source ∧ e x = 0 ∧
      e.target = ProngedModels.prongDomain (2 * n) ∧ e.source ⊆ U ∧
      ∀ z ∈ e.source, f z = f x + (r : ℂ) ^ n * (e z) ^ n := by
  let E := E₀.restrOpen U hU
  have hxE : x ∈ E.source := ⟨hxE₀, hxU⟩
  have hE0 : E x = 0 := hE₀0
  have hp : ∀ z ∈ E.source, f z = f x + (E z) ^ n :=
    fun z hz => hp₀ z hz.1
  have h0 : (0 : ℂ) ∈ E.target := hE0 ▸ E.map_source hxE
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp E.open_target 0 h0
  let r : ℝ := ε / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
  let H : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (r : ℂ)⁻¹ (inv_ne_zero hr0)
  let G := E.trans H.toOpenPartialHomeomorph
  have hGs : G.source = E.source := by
    simp only [G, OpenPartialHomeomorph.trans_source,
      Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ]
  have hGval (z : ℂ) : G z = (r : ℂ)⁻¹ * E z := rfl
  have hscaled (w : ℂ) : (r : ℂ) * H w = w := by
    change (r : ℂ) * ((r : ℂ)⁻¹ * w) = w
    rw [← mul_assoc, mul_inv_cancel₀ hr0, one_mul]
  have hQt : ProngedModels.prongDomain (2 * n) ⊆ G.target := by
    intro w hw
    change w ∈ (E.trans H.toOpenPartialHomeomorph).target
    rw [OpenPartialHomeomorph.trans_target]
    refine ⟨mem_univ _, ?_⟩
    change ((r : ℂ)⁻¹)⁻¹ * w ∈ E.target
    rw [inv_inv]
    apply hball
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr]
    have hbound := ProngedModels.norm_lt_two_of_mem_prongDomain_even hn hw
    dsimp [r]
    nlinarith
  let e := (G.symm.restrOpen (ProngedModels.prongDomain (2 * n))
    (ProngedModels.isOpen_prongDomain (2 * n))).symm
  have hes : e.source = G.source ∩ G ⁻¹' ProngedModels.prongDomain (2 * n) := rfl
  have het : e.target = ProngedModels.prongDomain (2 * n) := by
    change G.target ∩ ProngedModels.prongDomain (2 * n) = _
    exact inter_eq_right.mpr hQt
  have heval (z : ℂ) : e z = G z := rfl
  have hxe : x ∈ e.source := by
    rw [hes, hGs]
    refine ⟨hxE, ?_⟩
    change G x ∈ ProngedModels.prongDomain (2 * n)
    rw [hGval, hE0, mul_zero]
    change (0 : ℂ) ^ (2 * n) ∈ ProngedModels.oneProngDomain
    rw [zero_pow (by omega)]
    exact ⟨0, ProngedModels.zero_mem_modelSquare, by simp⟩
  refine ⟨e, r, hr, hxe, ?_, het, ?_, ?_⟩
  · rw [heval, hGval, hE0, mul_zero]
  · intro z hz
    exact (hGs ▸ (hes ▸ hz).1).2
  · intro z hz
    have hzE : z ∈ E.source := hGs ▸ (hes ▸ hz).1
    rw [hp z hzE]
    congr 1
    rw [heval, hGval, ← mul_pow, ← mul_assoc, mul_inv_cancel₀ hr0, one_mul]



/-- Normalise the existing holomorphic power coordinate so that its target
is exactly the manuscript's even-pronged square model. -/
theorem exists_pronged_power_chart_within
    (f : ℂ → ℂ) (x : ℂ) (hf : AnalyticAt ℂ f x)
    (hnc : ¬ ∃ c : ℂ, f =ᶠ[𝓝 x] (fun _ => c))
    (U : Set ℂ) (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ (n : ℕ) (e : OpenPartialHomeomorph ℂ ℂ) (r : ℝ),
      0 < n ∧ 0 < r ∧ x ∈ e.source ∧ e x = 0 ∧
      e.target = ProngedModels.prongDomain (2 * n) ∧ e.source ⊆ U ∧
      ∀ z ∈ e.source, f z = f x + (r : ℂ) ^ n * (e z) ^ n := by
  obtain ⟨n, E₀, hn, hxE₀, hE₀0, hp₀⟩ := exists_local_power_coordinate f x hf hnc
  obtain ⟨e, r, hr, hxe, he0, het, hes, hp⟩ :=
    normalise_power_coordinate_within f x n E₀ hn hxE₀ hE₀0 hp₀ U hU hxU
  exact ⟨n, e, r, hn, hr, hxe, he0, het, hes, hp⟩

/-- The unrestricted form of the exact pronged power chart. -/
theorem exists_pronged_power_chart
    (f : ℂ → ℂ) (x : ℂ) (hf : AnalyticAt ℂ f x)
    (hnc : ¬ ∃ c : ℂ, f =ᶠ[𝓝 x] (fun _ => c)) :
    ∃ (n : ℕ) (e : OpenPartialHomeomorph ℂ ℂ) (r : ℝ),
      0 < n ∧ 0 < r ∧ x ∈ e.source ∧ e x = 0 ∧
      e.target = ProngedModels.prongDomain (2 * n) ∧
      ∀ z ∈ e.source, f z = f x + (r : ℂ) ^ n * (e z) ^ n := by
  obtain ⟨n, e, r, hn, hr, hxe, he0, het, _, hp⟩ :=
    exists_pronged_power_chart_within f x hf hnc univ isOpen_univ (mem_univ x)
  exact ⟨n, e, r, hn, hr, hxe, he0, het, hp⟩

/-- Charts carry path components of subsets of their source exactly onto
the corresponding path components in the image. -/
theorem chart_image_pathComponentIn
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) (A : Set X) (hA : A ⊆ e.source)
    (x : X) (hx : x ∈ A) :
    e '' pathComponentIn A x = pathComponentIn (e '' A) (e x) := by
  apply Subset.antisymm
  · rintro y ⟨z, hz, rfl⟩
    exact (show JoinedIn A x z from hz).map (e.continuousOn.mono hA)
  · intro y hy
    have hyim : y ∈ e '' A := pathComponentIn_subset hy
    have him : e '' A ⊆ e.target := by
      rintro z ⟨w, hw, rfl⟩
      exact e.map_source (hA hw)
    have hinv : e.symm '' (e '' A) = A := by
      ext z
      constructor
      · rintro ⟨w, ⟨v, hv, rfl⟩, rfl⟩
        simpa only [e.left_inv (hA hv)] using hv
      · intro hz
        exact ⟨e z, ⟨z, hz, rfl⟩, e.left_inv (hA hz)⟩
    have hz := (show JoinedIn (e '' A) (e x) y from hy).map
      (e.symm.continuousOn.mono him)
    rw [hinv, e.left_inv (hA hx)] at hz
    exact ⟨e.symm y, hz, e.right_inv (him hyim)⟩

/-- A normalised power chart carries every local harmonic-level plaque
onto precisely a leaf of the author's pronged model. -/
theorem pronged_power_chart_image_level
    (f : ℂ → ℂ) (x : ℂ) (n : ℕ) (e : OpenPartialHomeomorph ℂ ℂ)
    (r : ℝ) (hr : 0 < r)
    (het : e.target = ProngedModels.prongDomain (2 * n))
    (hp : ∀ z ∈ e.source, f z = f x + (r : ℂ) ^ n * (e z) ^ n)
    (y : ℂ) (hy : y ∈ e.source) :
    e '' pathComponentIn ({z | (f z).im = (f y).im} ∩ e.source) y =
      ProngedModels.prongLeaf (2 * n) (e y) := by
  have hread (z : ℂ) (hz : z ∈ e.source) :
      (f z).im = (f x).im + r ^ n * (e z ^ n).im := by
    rw [hp z hz, ← Complex.ofReal_pow]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
  have hheight (z : ℂ) (hz : z ∈ e.source) :
      (f z).im = (f y).im ↔ (e z ^ n).im = (e y ^ n).im := by
    rw [hread z hz, hread y hy]
    constructor
    · intro h
      exact mul_left_cancel₀ (pow_ne_zero n (ne_of_gt hr)) (add_left_cancel h)
    · intro h
      rw [h]
  have himage : e '' ({z | (f z).im = (f y).im} ∩ e.source) =
      {w : ℂ | w ^ n ∈ ProngedModels.modelSquare ∧ (w ^ n).im = (e y ^ n).im} := by
    ext w
    constructor
    · rintro ⟨z, ⟨hzf, hzs⟩, rfl⟩
      refine ⟨?_, (hheight z hzs).mp hzf⟩
      have hzT := e.map_source hzs
      rwa [het, ProngedModels.prongDomain_even] at hzT
    · rintro ⟨hwQ, hwh⟩
      have hwt : w ∈ e.target := by
        rw [het, ProngedModels.prongDomain_even]
        exact hwQ
      have hws := e.map_target hwt
      refine ⟨e.symm w, ⟨(hheight _ hws).mpr ?_, hws⟩, e.right_inv hwt⟩
      simpa only [e.right_inv hwt] using hwh
  rw [chart_image_pathComponentIn e ({z | (f z).im = (f y).im} ∩ e.source)
    inter_subset_right y ⟨rfl, hy⟩, himage]
  exact (ProngedModels.prongLeaf_even (het ▸ e.map_source hy)).symm

/-- The local normal form includes exact equality of all plaques, not only
containment of the distinguished singular leaf. -/
theorem exists_pronged_chart_for_harmonic_levels
    (f : ℂ → ℂ) (x : ℂ) (hf : AnalyticAt ℂ f x)
    (hnc : ¬ ∃ c : ℂ, f =ᶠ[𝓝 x] (fun _ => c)) :
    ∃ (n : ℕ) (e : OpenPartialHomeomorph ℂ ℂ),
      0 < n ∧ x ∈ e.source ∧ e x = 0 ∧
      e.target = ProngedModels.prongDomain (2 * n) ∧
      ∀ y ∈ e.source,
        e '' pathComponentIn ({z | (f z).im = (f y).im} ∩ e.source) y =
          ProngedModels.prongLeaf (2 * n) (e y) := by
  obtain ⟨n, e, r, hn, hr, hxe, he0, het, hp⟩ := exists_pronged_power_chart f x hf hnc
  exact ⟨n, e, hn, hxe, he0, het,
    fun y hy => pronged_power_chart_image_level f x n e r hr het hp y hy⟩


/-- The chart may be chosen inside any prescribed open neighbourhood. -/
theorem exists_pronged_chart_for_harmonic_levels_within
    (f : ℂ → ℂ) (x : ℂ) (hf : AnalyticAt ℂ f x)
    (hnc : ¬ ∃ c : ℂ, f =ᶠ[𝓝 x] (fun _ => c))
    (U : Set ℂ) (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ (n : ℕ) (e : OpenPartialHomeomorph ℂ ℂ),
      0 < n ∧ x ∈ e.source ∧ e x = 0 ∧
      e.target = ProngedModels.prongDomain (2 * n) ∧ e.source ⊆ U ∧
      ∀ y ∈ e.source,
        e '' pathComponentIn ({z | (f z).im = (f y).im} ∩ e.source) y =
          ProngedModels.prongLeaf (2 * n) (e y) := by
  obtain ⟨n, e, r, hn, hr, hxe, he0, het, hes, hp⟩ :=
    exists_pronged_power_chart_within f x hf hnc U hU hxU
  exact ⟨n, e, hn, hxe, he0, het, hes,
    fun y hy => pronged_power_chart_image_level f x n e r hr het hp y hy⟩


/-- A regular holomorphic potential gives a regular square chart, contained
in any prescribed neighbourhood, with equality of all local level plaques. -/
theorem exists_regular_holomorphic_chart_within
    (f : ℂ → ℂ) (x : ℂ) (hf : AnalyticAt ℂ f x) (hd : deriv f x ≠ 0)
    (U : Set ℂ) (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ,
      x ∈ e.source ∧ e x = 0 ∧ e.target = ProngedModels.modelSquare ∧
      e.source ⊆ U ∧ ∀ y ∈ e.source,
        e '' pathComponentIn ({z | (f z).im = (f y).im} ∩ e.source) y =
          ProngedModels.modelSquare ∩ {w | w.im = (e y).im} := by
  let F : ℂ → ℂ := fun z => f z - f x
  have hF : AnalyticAt ℂ F x := hf.sub analyticAt_const
  have hFd : deriv F x = deriv f x := (hf.differentiableAt.hasDerivAt.sub_const (f x)).deriv
  have hs := hF.hasStrictDerivAt.hasStrictFDerivAt_equiv (hFd ▸ hd)
  let E₀ := hs.toOpenPartialHomeomorph F
  have hxE₀ : x ∈ E₀.source := hs.mem_toOpenPartialHomeomorph_source
  have hE₀0 : E₀ x = 0 := by change f x - f x = 0; exact sub_self _
  have hp₀ : ∀ z ∈ E₀.source, f z = f x + (E₀ z) ^ 1 := by
    intro z _
    change f z = f x + (f z - f x) ^ 1
    ring
  obtain ⟨e, r, hr, hxe, he0, het, hes, hp⟩ :=
    normalise_power_coordinate_within f x 1 E₀ (by omega) hxE₀ hE₀0 hp₀ U hU hxU
  have hetQ : e.target = ProngedModels.modelSquare := by
    simpa only [Nat.mul_one, ProngedModels.prongDomain_two] using het
  refine ⟨e, hxe, he0, hetQ, hes, ?_⟩
  intro y hy
  have hplaque := pronged_power_chart_image_level f x 1 e r hr het hp y hy
  simp only [Nat.mul_one] at hplaque
  rw [ProngedModels.prongLeaf_two (hetQ ▸ e.map_source hy)] at hplaque
  exact hplaque

end MCWDClassification
