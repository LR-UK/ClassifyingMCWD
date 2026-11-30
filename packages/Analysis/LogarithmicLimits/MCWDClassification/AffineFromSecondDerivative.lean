module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification

/-- The one-variable step at source lines 1136–1137: vanishing second
derivative on an open connected interval forces the local factor to be affine.
The local factorisation and the harmonic chain-rule calculation are not assumed
proved by this lemma; their scalar output is explicit. -/
theorem affine_on_of_second_deriv_eq_zero (α : ℝ → ℝ) (I : Set ℝ)
    (hIo : IsOpen I) (hIc : IsConnected I)
    (hα : DifferentiableOn ℝ α I) (hα' : DifferentiableOn ℝ (deriv α) I)
    (hsecond : ∀ t ∈ I, deriv (deriv α) t = 0) :
    ∃ a b : ℝ, ∀ t ∈ I, α t = a * t + b := by
  obtain ⟨x, hx⟩ := hIc.nonempty
  let a := deriv α x
  have hconst : ∀ t ∈ I, deriv α t = a := by
    intro t ht
    exact hIo.is_const_of_deriv_eq_zero hIc.isPreconnected hα' hsecond ht hx
  have hlin : Differentiable ℝ (fun t : ℝ => a * t) :=
    (differentiable_const a).mul differentiable_id
  have hder : I.EqOn (deriv α) (deriv (fun t : ℝ => a * t)) := by
    intro t ht
    rw [hconst t ht]
    symm
    exact ((hasDerivAt_id t).const_mul a).deriv.trans (by simp)
  obtain ⟨b, hb⟩ := hIo.exists_eq_add_of_deriv_eq hIc.isPreconnected hα hlin.differentiableOn hder
  exact ⟨a, b, hb⟩

/-- For a nonconstant local factor, the affine coefficient obtained from
the vanishing-second-derivative argument is nonzero. -/
theorem nonzero_affine_on_of_second_deriv_eq_zero (α : ℝ → ℝ) (I : Set ℝ)
    (hIo : IsOpen I) (hIc : IsConnected I)
    (hα : DifferentiableOn ℝ α I) (hα' : DifferentiableOn ℝ (deriv α) I)
    (hsecond : ∀ t ∈ I, deriv (deriv α) t = 0)
    (hn : ¬ ∃ c : ℝ, ∀ t ∈ I, α t = c) :
    ∃ a b : ℝ, a ≠ 0 ∧ ∀ t ∈ I, α t = a * t + b := by
  obtain ⟨a, b, hab⟩ := affine_on_of_second_deriv_eq_zero α I hIo hIc hα hα' hsecond
  refine ⟨a, b, ?_, hab⟩
  intro ha
  apply hn
  exact ⟨b, fun t ht => by simpa only [ha, zero_mul, zero_add] using hab t ht⟩

end MCWDClassification
