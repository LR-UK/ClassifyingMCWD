module
public import DefinitionSections.SurfaceConformalModels
public import MCWDClassification.Readable.PlaneModulusEquivalence
public import MCWDClassification.Readable.PlaneSetCompatibility
public import MCWDClassification.PlainMeromorphicCompatibility
public import MCWDClassification.ProperHolomorphicCompactRH
public import MCWDClassification.ProperHolomorphicGlobalConnectivityRH
public import MCWDClassification.ProvedNonproperBolschConnectivity
public import MCWDClassification.EntireWanderingTheoremA
public import MCWDClassification.Theorem15RevisedSemicontracting
public import MCWDClassification.AnnularPlaneDeckCyclicity
public import MCWDClassification.ConditionalFatouConnectivity
public import MCWDClassification.Prop52PublicLogarithmicLimit
public import MCWDClassification.Sections.Section05HarmonicMeasure
public import MCWDClassification.MeromorphicWanderingBehaviour
public import MCWDClassification.Sections.Section01Example
public import MCWDClassification.Sections.Section07Model
public import MCWDClassification.Sections.Section06Classification
public import MCWDClassification.Sections.Section01Distortion
public import MCWDClassification.Sections.Section01RadiusPropagation
public import MCWDClassification.Sections.Section04Foliations
public import MCWDClassification.Sections.Section04DynamicalFoliations
public import MCWDClassification.ThinSystemExactAnnuli
public import MCWDClassification.Sections.Section01Absorbing
public import MCWDClassification.Sections.Section01Foliations
public import MCWDClassification.Sections.Section04GrandOrbits
public import MCWDClassification.Sections.Section05Harmonic
public import MCWDClassification.Sections.Section05BoundaryComponents
public import MCWDClassification.Sections.Section05PositiveBoundary
public import MCWDClassification.Sections.Section04DoublyConnected
public import MCWDClassification.Sections.Section04Homomorphisms
public import MCWDClassification.Sections.Section02ContinuousLimits
public import MCWDClassification.Sections.Section04Limits
public import MCWDClassification.EventualClosedSubgroupTopology
public import MCWDClassification.Sections.Section02Realisation
public import MCWDClassification.Sections.Section03
public import MCWDClassification.Sections.Section03RadiusPropagation
public import MCWDClassification.Definitions
public import MCWDClassification.EventualGeometricLimits
public import MCWDClassification.InjectivityRadius
public import MCWDClassification.SurfaceDistortionLimit
public import MCWDClassification.Sections.Section02Injectivity
public import MCWDClassification.Sections.Section03Distortion
public import MCWDClassification.Sections.Section02Preferred
public import MCWDClassification.Readable.PlaneRealisation
public import MCWDClassification.Readable.TopologicalFoliationTheorems
public import MCWDClassification.Readable.TopologicalSectionFour
/-! Proofs of the seven introduction statements in Challenge. Source:
source/MCWD.pdf. This module does not import Challenge or the statement-only
companions. Its libraries share mathematical data from DefinitionSections. -/
@[expose] public section
noncomputable section
namespace MCWDClassificationPalomar
open MCWDClassification AreaDeficit.Surfaces Function Set Filter Metric
open Topology TopologicalSpace MeasureTheory
open scoped Manifold BigOperators Topology ContDiff ENNReal
open Implementation
theorem proposition_1_1 (f : ℂ → ℂ) (hf : IsMeromorphic f)
    (U : Set ℂ) (hU : IsWanderingDomain f U) (z w : U) :
    (∀ n : ℕ,
      Real.exp (-2 * hyperbolicDistance U z w) * (1 - orbitLambda f U n w) ≤
        1 - orbitLambda f U n z ∧
      1 - orbitLambda f U n z ≤
        Real.exp (2 * hyperbolicDistance U z w) * (1 - orbitLambda f U n w)) ∧
    (Summable (fun n => 1 - orbitLambda f U n z) ↔
      Summable (fun n => 1 - orbitLambda f U n w)) ∧
    (Tendsto (fun K : ℕ => ∑ n ∈ Finset.range K, (1 - orbitLambda f U n z)) atTop atTop ↔
      Tendsto (fun K : ℕ => ∑ n ∈ Finset.range K, (1 - orbitLambda f U n w)) atTop atTop) ∧
    (Set.Finite {n | (1 - orbitLambda f U n z) ≠ 0} ↔
      Set.Finite {n | (1 - orbitLambda f U n w) ≠ 0}) := by
  have H := (isWanderingDomain_iff f hf U).mp hU
  simpa only [initialDistance_eq_set f hf (U := U) hU,orbitLambda_eq_set f hf (U := U) hU] using
    MCWDClassificationLegacy.proposition_1_1 f hf U H z w

theorem proposition_1_4 (f : ℂ → ℂ) (hf : IsMeromorphic f)
    (U : Set ℂ) (hU : IsWanderingDomain f U) (z₀ : U) (nk : ℕ → ℕ)
    (hz : Tendsto (fun k => orbitRadius f U (nk k) z₀)
      atTop (𝓝 0)) :
    ∀ w : U, Tendsto (fun k => orbitRadius f U (nk k) w)
      atTop (𝓝 0) := by
  have H := (isWanderingDomain_iff f hf U).mp hU
  intro w
  simpa only [orbitRadius_eq_set f hf (U := U) hU] using
    MCWDClassificationLegacy.proposition_1_4 f hf U H z₀ nk
      (by simpa only [orbitRadius_eq_set f hf (U := U) hU] using hz) w

theorem theorem_1_5 (f : ℂ → ℂ) (hf : IsTranscendentalMeromorphic f)
    {U : Set ℂ} (hU : IsWanderingDomain f U) :
    (IsGloballyContracting f U ∧
      (HasEventualConnectivity f U 1 ∨ HasEventualConnectivity f U 2 ∨
       HasEventualConnectivity f U ⊤ ∨ ¬ ∃ c, HasEventualConnectivity f U c)) ∨
    (IsEssentiallyThick f U ∧ IsGloballySemiContracting f U ∧
      (HasEventualConnectivity f U 1 ∨ HasEventualConnectivity f U 2 ∨
       HasEventualConnectivity f U ⊤ ∨ ¬ ∃ c, HasEventualConnectivity f U c)) ∨
    (IsEssentiallyThin f U ∧ IsInfinitesimallySemiContracting f U ∧ IsBimodal f U ∧
      (HasEventualConnectivity f U 2 ∨ HasEventualConnectivity f U ⊤) ∧
      ∀ z : U, Tendsto (fun n => orbitRadius f U n z) atTop (𝓝 0)) ∨
    (IsEssentiallyThick f U ∧ IsGloballyEventuallyIsometric f U ∧
      ∃ c, HasEventualConnectivity f U c) ∨
    (IsEssentiallyThick f U ∧ IsLocallyEventuallyIsometric f U ∧
      ¬ IsGloballyEventuallyIsometric f U ∧ HasEventualConnectivity f U ⊤) ∨
    (IsEssentiallyThin f U ∧ IsInfinitesimallyEventuallyIsometric f U ∧
      IsTrimodal f U ∧ HasEventualConnectivity f U 2 ∧
      ∀ z : U, Tendsto (fun n => orbitRadius f U n z) atTop (𝓝 0)) := by
  have H := (isWanderingDomain_iff f hf.1 U).mp hU
  simp only [IsInfinitesimallySemiContracting_iff_set f hf.1 (U := U) hU,
    IsInfinitesimallyEventuallyIsometric_iff_set f hf.1 (U := U) hU,
    IsEssentiallyThin_iff_set f hf.1 (U := U) hU,
    IsEssentiallyThick_iff_set f hf.1 (U := U) hU,
    IsGloballyContracting_iff_set f hf.1 (U := U) hU,
    IsGloballySemiContracting_iff_set f hf.1 (U := U) hU,
    IsGloballyEventuallyIsometric_iff_set f hf.1 (U := U) hU,
    IsLocallyEventuallyIsometric_iff_set f hf.1 (U := U) hU,
    HasEventualConnectivity_iff_set f hf.1 (U := U) hU,
    IsBimodal_iff_set f hf.1 (U := U) hU,
    IsTrimodal_iff_set f hf.1 (U := U) hU,
    orbitRadius_eq_set f hf.1 (U := U) hU]
  exact MCWDClassificationLegacy.theorem_1_5 f hf H

theorem theorem_1_6 :
    ∃ f : ℂ → ℂ, IsTranscendentalMeromorphic f ∧
      ∃ U : Set ℂ, IsWanderingDomain f U ∧ IsLocallyEventuallyIsometric f U ∧
        ¬ IsGloballyEventuallyIsometric f U := by
  obtain ⟨f,hf,U,H,hl,hn⟩ := MCWDClassificationLegacy.theorem_1_6
  have hU := (isWanderingDomain_iff f hf.1 U).mpr H
  exact ⟨f,hf,U,hU,(IsLocallyEventuallyIsometric_iff_set f hf.1 hU).mpr hl,
    mt (IsGloballyEventuallyIsometric_iff_set f hf.1 hU).mp hn⟩

theorem theorem_1_8
    (f : ℂ → ℂ) (hf : IsMeromorphic f) {U : Set ℂ} (hU : IsWanderingDomain f U)
    (hthin : IsEssentiallyThin f U) (hiso : IsInfinitesimallyEventuallyIsometric f U) :
    HasEventualConnectivity f U 2 ∧
    (∀ w : U, Tendsto (fun n => orbitRadius f U n w) atTop (𝓝 0)) ∧
    Tendsto (fun n => annulusModulus (forwardDomain f U n)) atTop (𝓝 ⊤) ∧
    ∃ C L : SingularFoliation U,
      planeDynamicalFoliation f U C ∧ planeHarmonicFoliation C ∧
      planeContractingFoliation f U C ∧
      (∀ E : SingularFoliation U, planeContractingFoliation f U E →
        E = C) ∧
      planeDynamicalFoliation f U L ∧ planeHarmonicFoliation L ∧
      planeEventuallyIsometricFoliation f U L ∧
      (∀ E : SingularFoliation U, planeEventuallyIsometricFoliation f U E →
        E = L) := by
  let Ω : Opens ℂ := ⟨U, Implementation.wanderingDomain_isOpen f hU⟩
  have hmod (n : ℕ) :
      surfaceAnnulusModulus (Implementation.forwardDomainOpens f Ω n) =
        annulusModulus (forwardDomain f U n) :=
    (Implementation.planeAnnulusModulus_eq_surface
      (Implementation.forwardDomainOpens f Ω n)).symm
  obtain ⟨hconn, hradius, hm, C, L, hdC, hhC, hcC, huC, hdL, hhL, hiL, huL⟩ :=
    TopologicalImplementation.planeTheorem18Public f hf (U := Ω) hU hthin hiso
  refine ⟨hconn, hradius, ?_, C, L, hdC, hhC, hcC, huC, hdL, hhL, hiL, huL⟩
  simpa only [hmod] using hm

theorem theorem_1_9
    (f : ℂ → ℂ) (hf : IsMeromorphic f) {U : Set ℂ} (hU : IsWanderingDomain f U)
    (hthin : IsEssentiallyThin f U) (hsemi : IsInfinitesimallySemiContracting f U) :
    (∀ w : U, Tendsto (fun n => orbitRadius f U n w) atTop (𝓝 0)) ∧
    ∃ (C : SingularFoliation U) (A : ℕ → Set ℂ) (n₀ : ℕ),
      (∀ n ≥ n₀,
        IsOpen (A n) ∧ A n ⊆ forwardDomain f U n ∧
        homotopicallyNontrivialIn (A n) (forwardDomain f U n) ∧
        IsDoublyConnected (A n) ∧
        f '' A n ⊆ A (n+1) ∧
        IsCoveringMap (Set.rangeFactorization (fun x : A n => f x))) ∧
      Tendsto (fun n => annulusModulus (A n)) atTop (𝓝 ⊤) ∧
      (∀ K : Set ℂ, IsCompact K → K ⊆ U → ∀ᶠ n in atTop,
        f^[n] '' K ⊆ A n) ∧
      planeDynamicalFoliation f U C ∧ planeHarmonicFoliation C ∧
      planeContractingFoliation f U C ∧
      (∀ E : SingularFoliation U, planeContractingFoliation f U E →
        E = C) := by
  let Ω : Opens ℂ := ⟨U, Implementation.wanderingDomain_isOpen f hU⟩
  obtain ⟨hr,C,A,n₀,hA,hm,habs,hd,hH,hc,hu⟩ :=
    TopologicalImplementation.planeTheorem19Public f hf (U := Ω) hU hthin hsemi
  refine ⟨hr,C,(fun n => (A n : Set ℂ)),n₀,?_,?_,habs,hd,hH,hc,hu⟩
  · intro n hn
    exact ⟨(A n).isOpen,hA n hn⟩
  · simpa only [← Implementation.planeAnnulusModulus_eq_surface] using hm

theorem theorem_A
    (f : ℂ → ℂ) (hf : IsMeromorphic f)
    (hent : AnalyticOnNhd ℂ f Set.univ)
    {U : Set ℂ} (hU : IsWanderingDomain f U) (hsc : IsSimplyConnected (U : Set ℂ)) :
    (IsInfinitesimallyContracting f U → IsGloballyContracting f U) ∧
    (IsInfinitesimallySemiContracting f U → IsGloballySemiContracting f U) ∧
    (IsInfinitesimallyEventuallyIsometric f U →
      IsGloballyEventuallyIsometric f U) := by
  have H := (isWanderingDomain_iff f hf U).mp hU
  simpa only [IsInfinitesimallyContracting_iff_set f hf (U := U) hU,
    IsInfinitesimallySemiContracting_iff_set f hf (U := U) hU,
    IsInfinitesimallyEventuallyIsometric_iff_set f hf (U := U) hU,
    IsEssentiallyThin_iff_set f hf (U := U) hU,
    IsEssentiallyThick_iff_set f hf (U := U) hU,
    IsGloballyContracting_iff_set f hf (U := U) hU,
    IsGloballySemiContracting_iff_set f hf (U := U) hU,
    IsGloballyEventuallyIsometric_iff_set f hf (U := U) hU,
    IsLocallyEventuallyIsometric_iff_set f hf (U := U) hU,
    HasEventualConnectivity_iff_set f hf (U := U) hU,
    IsBimodal_iff_set f hf (U := U) hU,
    IsTrimodal_iff_set f hf (U := U) hU,
    orbitRadius_eq_set f hf (U := U) hU] using
    MCWDClassificationLegacy.theorem_A f hf hent H hsc

end MCWDClassificationPalomar
