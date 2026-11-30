module
public import MCWDClassification.HarmonicPlaqueRefinement
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

@[expose] public section
open Set Filter Topology InnerProductSpace
noncomputable section
namespace MCWDClassification

/-- A nonconstant holomorphic germ has nonconstant imaginary part on every
connected open neighbourhood on which it is holomorphic. -/
theorem imaginary_nonconstant_of_nonconstant_germ
    (q : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) (hc : IsConnected U)
    (hq : AnalyticOnNhd ℂ q U) (a : ℂ) (ha : a ∈ U)
    (hn : ¬ ∃ c : ℂ, q =ᶠ[𝓝 a] (fun _ => c)) :
    ∃ x ∈ U, ∃ y ∈ U, (q x).im ≠ (q y).im := by
  by_contra h
  push Not at h
  have hi : ∀ x ∈ U, (q x).im = (q a).im := fun x hx => h x hx a ha
  obtain ⟨b, hb⟩ := hq.eq_const_of_im_eq_const hi hU hc
  apply hn
  refine ⟨b, ?_⟩
  filter_upwards [hU.mem_nhds ha] with x hx
  exact hb x hx

/-- The local harmonic comparison applies directly to nonconstant
holomorphic potentials in a surface coordinate chart. -/
theorem holomorphic_plaques_eq_of_leaf_constancy
    (p q : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) (hc : IsConnected U)
    (hp : AnalyticOnNhd ℂ p U) (hq : AnalyticOnNhd ℂ q U)
    (a : ℂ) (ha : a ∈ U)
    (hpn : ¬ ∃ c : ℂ, p =ᶠ[𝓝 a] (fun _ => c))
    (hqn : ¬ ∃ c : ℂ, q =ᶠ[𝓝 a] (fun _ => c))
    (hleaf : ∀ x ∈ U,
      ∀ y ∈ connectedComponentIn ({w | (p w).im = (p x).im} ∩ U) x,
        (q y).im = (q x).im) :
    ∀ x ∈ U, connectedComponentIn ({w | (p w).im = (p x).im} ∩ U) x =
      connectedComponentIn ({w | (q w).im = (q x).im} ∩ U) x := by
  exact harmonic_plaques_eq_of_leaf_constancy
    (fun x => (p x).im) (fun x => (q x).im) U hU hc.isPreconnected
    (fun x hx => (hp x hx).harmonicAt_im)
    (fun x hx => (hq x hx).harmonicAt_im)
    (imaginary_nonconstant_of_nonconstant_germ p U hU hc hp a ha hpn)
    (imaginary_nonconstant_of_nonconstant_germ q U hU hc hq a ha hqn) hleaf

end MCWDClassification
