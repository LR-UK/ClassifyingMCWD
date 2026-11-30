module
public import StatementSections.Section05
public import DefinitionSections.Section06

/-!
# Statement companion — Section 6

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

/-! ## Section 6 -/

/- Paper 6.1; source/MCWD.pdf.
Internal dynamics of non-autonomous systems on hyperbolic surfaces
 Let F=(Uₙ,fₙ)ₙ₌₀^∞ be a non-autonomous
  system of holomorphic maps between hyperbolic Riemann surfaces. Then
   one of the following holds.

    (1)
     F is globally contracting.
   (2) F is essentially thick and globally semi-contracting. Either
       δₙ(z)→∞ for all z∈ U₀, or for all z∈ U₀, δₙ(z) is eventually non-increasing and tends to
       a positive finite value as n→∞.
    (3)  F is essentially thin, infinitesimally semi-contracting and bimodal. Furthermore,
     δₙ(z) is eventually non-increasing and
          δₙ(z)→ 0 for all z∈ U₀.
    (4) F is essentially thick and locally eventually isometric.
     For every z∈ U₀, the sequence (δₙ(z))ₙ₌₀^∞ is eventually
      constant.


    (5) F is essentially thin, infinitesimally eventually isometric and trimodal.
    The domain Uₙ is doubly connected
       for all sufficiently large n, and δₙ(z)→ 0 for all z∈ U₀.
-/
theorem theorem_6_1 (F : HyperbolicSystem) :
    F.GloballyContracting ∨
    (F.EssentiallyThick ∧ F.GloballySemiContracting ∧
      ((∀ z : F.U 0,
          Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 ⊤)) ∨
       (∀ z : F.U 0, ∃ r : ℝ≥0∞, 0 < r ∧ r < ⊤ ∧
          Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 r) ∧
          ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ m,
            F.orbitInjectivityRadius n z ≤ F.orbitInjectivityRadius m z))) ∨
    (F.EssentiallyThin ∧ F.InfinitesimallySemiContracting ∧ F.Bimodal ∧
      ∀ z : F.U 0,
        Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 0) ∧
        ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ m,
          F.orbitInjectivityRadius n z ≤ F.orbitInjectivityRadius m z) ∨
    (F.EssentiallyThick ∧ F.LocallyEventuallyIsometric ∧
      ∀ z : F.U 0, ∃ N : ℕ, ∀ n ≥ N,
        F.orbitInjectivityRadius n z = F.orbitInjectivityRadius N z) ∨
    (F.EssentiallyThin ∧ F.InfinitesimallyEventuallyIsometric ∧ F.Trimodal ∧
      (∃ N : ℕ, ∀ n ≥ N, MCWDClassificationPalomar.IsDoublyConnected (F.U n)) ∧
      ∀ z : F.U 0,
        Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 0)) := by
  sorry

/- Paper 6.2; source/MCWD.pdf.
Connectivities of Fatou components

Let f be a transcendental meromorphic function with a wandering domain U. Then, one of the following holds:

    (i) All Uₙ, n≥ 0, are infinitely connected;
    (ii) There exists $k\in\mathbb{N}$, k≥ 3, such that U has eventual connectivity k;
    (iii) For all large n, c(Uₙ)∈{1, 2}.
-/
theorem lemma_6_2
    (f : ℂ → ℂ) (hf : IsTranscendentalMeromorphic f)
    {U : Opens ℂ} (hU : IsWanderingDomain f U) :
    (∀ n, connectivity (forwardDomain f U n) = ⊤) ∨
    (∃ k : ℕ, 3 ≤ k ∧ HasEventualConnectivity f U (k : ℕ∞)) ∨
    (∃ N : ℕ, ∀ n ≥ N,
      connectivity (forwardDomain f U n) = 1 ∨ connectivity (forwardDomain f U n) = 2) := by
  sorry


end MCWDClassificationPalomar
