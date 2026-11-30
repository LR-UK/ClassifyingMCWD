module
public import StatementSections.Section02
public import DefinitionSections.Section03

/-!
# Statement companion — Section 3

Source: source/MCWD.pdf.
This file preserves the paper's statements for reading and checking.
The deliberate sorry placeholders are statement-only; SectionSolutions.lean supplies
the corresponding proved declarations. This file is not selected by the
introduction-only Palomar Comparator configuration and is not a proof dependency.
-/
@[expose] public section
noncomputable section
namespace MCWDClassificationPalomar
open Set Function Filter Metric Topology TopologicalSpace MeasureTheory MCWDClassification AreaDeficit.Surfaces
open scoped Manifold ContDiff ENNReal BigOperators

/-! ## Section 3 -/

/- Paper 3.1; source/MCWD.pdf.
Hyperbolic distances

Let z, w∈𝔻 be such that 0 ≤ z ≤ w < 1. Then

\[ d_\DD(z, w) = \log\left(\frac{1 + w}{1 - w}\cdot\frac{1 - z}{1 + z}\right). \]
-/
theorem lemma_3_1 {z w : ℝ} (hz : 0 ≤ z) (hzw : z ≤ w) (hw : w < 1) :
    RiemannDynamics.hyperbolicDistDisk (z : ℂ) (w : ℂ) =
      Real.log ((1 + w) / (1 - w) * ((1 - z) / (1 + z))) := by
  sorry

/- Paper 3.2; source/MCWD.pdf.
Hyperbolic distortion and hyperbolic distance

Let g: X→ Y be a holomorphic map between hyperbolic Riemann surfaces. For p∈ X, let λ(p) ≔ ‖D g(p)‖_X^Y. Then, for any z, w∈ X,

e^(-2d_X(z, w))(1 - λ(w)) ≤ 1 - λ(z) ≤ e^(2d_X(z, w))(1 - λ(w)).
-/
theorem lemma_3_2 {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [T2Space M] [ConnectedSpace M]
    [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space N] [ConnectedSpace N]
    (p : DiscCover M) (q : DiscCover N) {f : M → N}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (z w : M) :
    Real.exp (-2 * coverDistance p z w) * (1 - hyperbolicDistortion p q f w) ≤
      1 - hyperbolicDistortion p q f z ∧
    1 - hyperbolicDistortion p q f z ≤
      Real.exp (2 * coverDistance p z w) * (1 - hyperbolicDistortion p q f w) := by
  sorry

/- Paper 3.3; source/MCWD.pdf.
Let F=(Uₙ, fₙ)ₙ₌₀^∞ be a non-autonomous system on hyperbolic
 surfaces. Then, for all n≥ 0 and any z, w∈ U₀,

e^(-2d_(U_0)(z,w)) (1 - λₙ(w)) ≤ 1 - λₙ(z) ≤
e^(2d_(U_0)(z,w))(1 - λₙ(w)).

In particular, whether the series

∑ₙ₌₀^∞ (1 - λₙ(z))

converges, diverges, or has a finite number of non-zero terms does not depend on the choice of z∈ U₀.
-/
theorem proposition_3_3 (F : HyperbolicSystem) (z w : F.U 0) :
    (∀ n : ℕ,
      Real.exp (-2 * F.orbitDistance 0 z w) * (1 - F.distortion n w) ≤
        1 - F.distortion n z ∧
      1 - F.distortion n z ≤
        Real.exp (2 * F.orbitDistance 0 z w) * (1 - F.distortion n w)) ∧
    (Summable (fun n => 1 - F.distortion n z) ↔
      Summable (fun n => 1 - F.distortion n w)) ∧
    (Tendsto (fun K : ℕ => ∑ n ∈ Finset.range K, (1 - F.distortion n z)) atTop atTop ↔
      Tendsto (fun K : ℕ => ∑ n ∈ Finset.range K, (1 - F.distortion n w)) atTop atTop) ∧
    (Set.Finite {n | 1 - F.distortion n z ≠ 0} ↔
      Set.Finite {n | 1 - F.distortion n w ≠ 0}) := by
  sorry

/- Paper 3.4; source/MCWD.pdf.
Let F=(Uₙ, fₙ)ₙ₌₀^∞ be a non-autonomous system on hyperbolic
 surfaces. Let z∈ U₀.
If (nₖ)ₖ₌₀^∞ is a sequence such that δ_(n_k)(z)→ 0, then δ_(n_k)(w)→ 0 for all w∈ U₀.
(Recall from \eqref{eqn:deltan_nonaut} that δₙ(w) ≔ inj_(U_n)(f₀ⁿ(w)) for
n≥ 0 and w∈ U₀.)
-/
theorem proposition_3_4 (F : HyperbolicSystem) (z : F.U 0) (nk : ℕ → ℕ)
    (hz : Tendsto (fun k => injectivityRadius (F.discCover (nk k)) (F.orbit z (nk k)))
      atTop (nhds 0)) :
    ∀ w : F.U 0,
      Tendsto (fun k => injectivityRadius (F.discCover (nk k)) (F.orbit w (nk k)))
        atTop (nhds 0) := by
  sorry


end MCWDClassificationPalomar
