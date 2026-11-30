module
public import MCWDClassification.AnnulusLogarithmicComparison
public import Mathlib.Analysis.Complex.AbsMax

@[expose] public section
open Set Filter Topology
noncomputable section
namespace MCWDClassification

/-- A holomorphic function on a vertical strip with affine logarithmic norm
is a constant multiple of the corresponding exponential. -/
theorem exponential_model_of_log_norm_on_strip
    (F : ℂ → ℂ) (l u A B : ℝ) (hlu : l < u)
    (hF : DifferentiableOn ℂ F {z : ℂ | l < z.re ∧ z.re < u})
    (hne : ∀ z : ℂ, l < z.re ∧ z.re < u → F z ≠ 0)
    (hlog : ∀ z : ℂ, l < z.re ∧ z.re < u → Real.log ‖F z‖ = A * z.re + B) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, l < z.re ∧ z.re < u →
      F z = c * Complex.exp ((A : ℂ) * z) := by
  let S : Set ℂ := {z : ℂ | l < z.re ∧ z.re < u}
  let Q : ℂ → ℂ := fun z => F z / Complex.exp ((A : ℂ) * z)
  have hS : IsOpen S := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hconn : IsPreconnected S :=
    ((convex_halfSpace_re_gt l).inter (convex_halfSpace_re_lt u)).isPreconnected
  have hden : Differentiable ℂ (fun z : ℂ => Complex.exp ((A : ℂ) * z)) :=
    ((differentiable_const (A : ℂ)).mul differentiable_id).cexp
  have hQ : DifferentiableOn ℂ Q S :=
    hF.div hden.differentiableOn (fun z _ => Complex.exp_ne_zero _)
  have hnorm : ∀ z ∈ S, ‖Q z‖ = Real.exp B := by
    intro z hz
    have hn := congrArg Real.exp (hlog z hz)
    rw [Real.exp_log (norm_pos_iff.mpr (hne z hz))] at hn
    change ‖F z / Complex.exp ((A : ℂ) * z)‖ = Real.exp B
    rw [norm_div, hn, Complex.norm_exp]
    have hre : ((A : ℂ) * z).re = A * z.re := by simp
    rw [hre, Real.exp_add]
    field_simp
  let z₀ : ℂ := (((l + u) / 2 : ℝ) : ℂ)
  have hz₀ : z₀ ∈ S := by
    change l < ((l + u) / 2) ∧ ((l + u) / 2) < u
    constructor <;> linarith
  have hmax : IsMaxOn (norm ∘ Q) S z₀ := by
    intro z hz
    change ‖Q z‖ ≤ ‖Q z₀‖
    rw [hnorm z hz, hnorm z₀ hz₀]
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hconn hS hQ hz₀ hmax
  refine ⟨Q z₀, norm_pos_iff.mp ?_, ?_⟩
  · rw [hnorm z₀ hz₀]
    exact Real.exp_pos B
  · intro z hz
    have heq : Q z = Q z₀ := hconst hz
    exact (div_eq_iff (Complex.exp_ne_zero _)).mp heq

/-- The logarithmic formula for an annulus coordinate gives an exponential
model on the strip covering its source. -/
theorem annulus_coordinate_exponential_model
    (e : OpenPartialHomeomorph ℂ ℂ) (r A B : ℝ)
    (hr : 0 < r) (hr1 : r < 1)
    (hs : e.source = {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1})
    (he : DifferentiableOn ℂ e e.source)
    (hne : ∀ z ∈ e.source, e z ≠ 0)
    (hlog : ∀ z ∈ e.source, Real.log ‖e z‖ = A * Real.log ‖z‖ + B) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, Real.log r < z.re ∧ z.re < 0 →
      e (Complex.exp z) = c * Complex.exp ((A : ℂ) * z) := by
  have hmaps : MapsTo Complex.exp {z : ℂ | Real.log r < z.re ∧ z.re < 0} e.source := by
    intro z hz
    rw [hs]
    change r < ‖Complex.exp z‖ ∧ ‖Complex.exp z‖ < 1
    rw [Complex.norm_exp]
    constructor
    · simpa only [Real.exp_log hr] using Real.exp_lt_exp.mpr hz.1
    · exact Real.exp_lt_one_iff.mpr hz.2
  apply exponential_model_of_log_norm_on_strip (fun z => e (Complex.exp z))
    (Real.log r) 0 A B (Real.log_neg hr hr1)
  · exact he.comp Complex.differentiable_exp.differentiableOn hmaps
  · intro z hz
    exact hne _ (hmaps hz)
  · intro z hz
    simpa only [Complex.norm_exp, Real.log_exp] using hlog _ (hmaps hz)


/-- Periodicity of the exponential covering forces the model coefficient
to be an integer. -/
theorem exponential_model_coefficient_integer
    (f : ℂ → ℂ) (l u A : ℝ) (hlu : l < u)
    (c : ℂ) (hc : c ≠ 0)
    (hmodel : ∀ z : ℂ, l < z.re ∧ z.re < u →
      f (Complex.exp z) = c * Complex.exp ((A : ℂ) * z)) :
    ∃ n : ℤ, A = (n : ℝ) := by
  let z₀ : ℂ := (((l + u) / 2 : ℝ) : ℂ)
  let z₁ : ℂ := z₀ + 2 * Real.pi * Complex.I
  have hz₀ : l < z₀.re ∧ z₀.re < u := by
    change l < (l + u) / 2 ∧ (l + u) / 2 < u
    constructor <;> linarith
  have hz₁ : l < z₁.re ∧ z₁.re < u := by
    simpa [z₁] using hz₀
  have hp : Complex.exp z₁ = Complex.exp z₀ := Complex.exp_periodic z₀
  have heq : Complex.exp ((A : ℂ) * z₁) = Complex.exp ((A : ℂ) * z₀) := by
    apply mul_left_cancel₀ hc
    rw [← hmodel z₁ hz₁, ← hmodel z₀ hz₀, hp]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  refine ⟨n, ?_⟩
  have hi := congrArg Complex.im hn
  simp [z₁, z₀, Complex.mul_im, Complex.mul_re] at hi
  nlinarith [Real.pi_pos]

end MCWDClassification
