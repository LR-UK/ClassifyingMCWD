module
public import MCWDClassification.OmittedValuesCompactBoundAlternative
public import MCWDClassification.ShrinkingCircleMeromorphicRemoval
public import MCWDClassification.Prop52FiniteDiscSphericalLimit
@[expose] public section
noncomputable section
open Set Filter Metric Function Complex
open scoped Topology
set_option maxHeartbeats 1000000
namespace MCWDClassification

/-- Great Picard in its normalized isolated-singularity form, following
Taylor Proposition28.2: shrink the ACTUAL map, use omitted-values Montel
and Hurwitz, obtain full-circle bounds for f or1/f, then use the annular
maximum principle and removable-singularity theorem. No extension,
normality, infinite valence or boundedness conclusion is assumed. -/
theorem meromorphicAt_zero_of_holomorphic_punctured_unit_omits_zero_one
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball 0 1 \ {0}))
    (hzero : ∀ z ∈ ball (0 : ℂ) 1 \ {0},f z ≠ 0)
    (hone : ∀ z ∈ ball (0 : ℂ) 1 \ {0},f z ≠ 1) : MeromorphicAt f 0 := by
  let U : Set ℂ := ball 0 1 \ {0}
  have hU : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  let L : ℕ → ℝ := fun n => (1/2 : ℝ)^n
  have hLpos (n : ℕ) : 0 < L n := pow_pos (by norm_num) n
  have hLle (n : ℕ) : L n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hLlim : Tendsto L atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  let F : ℕ → ℂ → ℂ := fun n z => f ((L n : ℂ)*z)
  have hMap (n : ℕ) : MapsTo (fun z : ℂ => (L n : ℂ)*z) U U := by
    intro z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz.1
    have hn : ‖(L n : ℂ)*z‖ < 1 := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hLpos n)]
      exact (mul_le_of_le_one_left (norm_nonneg z) (hLle n)).trans_lt hz1
    exact ⟨mem_ball_zero_iff.mpr hn,mul_ne_zero (by exact_mod_cast (hLpos n).ne') hz.2⟩
  have hF (n : ℕ) : DifferentiableOn ℂ (F n) U := by
    have hlin : Differentiable ℂ (fun z : ℂ => (L n : ℂ)*z) := by fun_prop
    exact hf.comp hlin.differentiableOn (hMap n)
  let K := sphere (0 : ℂ) (1/2 : ℝ)
  have hKU : K ⊆ U := by
    intro z hz
    have hn : ‖z‖ = (1/2 : ℝ) := mem_sphere_zero_iff_norm.mp hz
    exact ⟨mem_ball_zero_iff.mpr (by linarith),fun he => by
      have he' : z = 0 := he
      rw [he',norm_zero] at hn
      norm_num at hn⟩
  obtain ⟨φ,hφ,hAlt⟩ := exists_subsequence_compact_norm_bound_or_inverse hU
    prop52_punctured_unit_disc_preconnected (isCompact_sphere 0 (1/2 : ℝ)) hKU F hF
    (fun n z hz => hzero _ (hMap n hz)) (fun n z hz => hone _ (hMap n hz))
  let ρ : ℕ → ℝ := fun n => L (φ n)/2
  have hρ (n : ℕ) : 0 < ρ n ∧ ρ n < 1 := by
    constructor
    · exact half_pos (hLpos (φ n))
    · have hh := hLle (φ n)
      dsimp [ρ]
      linarith
  have hρlim : Tendsto ρ atTop (𝓝 0) := by
    simpa only [ρ,Function.comp_def,zero_div] using (hLlim.comp hφ.tendsto_atTop).div_const 2
  have hread (n : ℕ) (z : ℂ) (hz : ‖z‖ = ρ n) :
      z/(L (φ n) : ℂ) ∈ K ∧ F (φ n) (z/(L (φ n) : ℂ)) = f z := by
    have hLn : (L (φ n) : ℂ) ≠ 0 := by exact_mod_cast (hLpos (φ n)).ne'
    constructor
    · apply mem_sphere_zero_iff_norm.mpr
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hLpos (φ n)),hz]
      change (L (φ n)/2)/L (φ n) = 1/2
      field_simp [(hLpos (φ n)).ne']
    · dsimp [F]
      rw [mul_div_cancel₀ z hLn]
  rcases hAlt with ⟨M,hM⟩ | ⟨M,hM⟩
  · apply meromorphicAt_zero_of_shrinking_circle_bounds f hf ρ hρ hρlim M
    intro n z hz
    have hh := hM n (z/(L (φ n) : ℂ)) (hread n z hz).1
    rwa [(hread n z hz).2] at hh
  · have hInv : DifferentiableOn ℂ (fun z => (f z)⁻¹) U := hf.inv hzero
    have hm : MeromorphicAt (fun z => (f z)⁻¹) 0 := by
      apply meromorphicAt_zero_of_shrinking_circle_bounds (fun z => (f z)⁻¹) hInv ρ hρ hρlim M
      intro n z hz
      have hh := hM n (z/(L (φ n) : ℂ)) (hread n z hz).1
      rwa [(hread n z hz).2] at hh
    have hh : MeromorphicAt (fun z => ((f z)⁻¹)⁻¹) 0 := hm.inv
    simpa only [inv_inv] using hh

/-- The same isolated-singularity theorem on ANY genuine punctured disc.
The original radius is retained through an invertible linear change of
source coordinate, not introduced as a meromorphic-extension premise. -/
theorem meromorphicAt_zero_of_holomorphic_punctured_ball_omits_zero_one
    (f : ℂ → ℂ) {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball 0 R \ {0}))
    (hzero : ∀ z ∈ ball (0 : ℂ) R \ {0},f z ≠ 0)
    (hone : ∀ z ∈ ball (0 : ℂ) R \ {0},f z ≠ 1) : MeromorphicAt f 0 := by
  let g : ℂ → ℂ := fun z => f ((R : ℂ)*z)
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hMap : MapsTo (fun z : ℂ => (R : ℂ)*z) (ball 0 1 \ {0}) (ball 0 R \ {0}) := by
    intro z hz
    refine ⟨mem_ball_zero_iff.mpr ?_,mul_ne_zero hRc hz.2⟩
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    have hn := mem_ball_zero_iff.mp hz.1
    nlinarith
  have hg : DifferentiableOn ℂ g (ball 0 1 \ {0}) := by
    have hh : Differentiable ℂ (fun z : ℂ => (R : ℂ)*z) := by fun_prop
    exact hf.comp hh.differentiableOn hMap
  have hm := meromorphicAt_zero_of_holomorphic_punctured_unit_omits_zero_one g hg
    (fun z hz => hzero _ (hMap hz)) (fun z hz => hone _ (hMap hz))
  have ha : AnalyticAt ℂ (fun z : ℂ => z/(R : ℂ)) 0 := by fun_prop
  have hm0 : MeromorphicAt g ((fun z : ℂ => z/(R : ℂ)) 0) := by
    simpa only [zero_div] using hm
  have hm' : MeromorphicAt (g ∘ (fun z : ℂ => z/(R : ℂ))) 0 :=
    MeromorphicAt.comp_analyticAt (f := g) (g := fun z : ℂ => z/(R : ℂ)) (x := 0) hm0 ha
  have he : g ∘ (fun z : ℂ => z/(R : ℂ)) = f := by
    funext z
    dsimp [g]
    rw [mul_div_cancel₀ z hRc]
  rwa [he] at hm'

end MCWDClassification
