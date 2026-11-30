module
public import DefinitionSections.SurfaceConformalModels
public import MCWDClassification.HarmonicTopologicalConversion
public import MCWDClassification.CanonicalTopologicalFoliationUniformCutoff
public import MCWDClassification.ReadableDynamicalReindexing
public import MCWDClassification.UniqueTopologicalContractingFoliations
public import MCWDClassification.UniqueTopologicalEventuallyIsometricFoliations
public import MCWDClassification.Readable.HarmonicFoliationModels
public import MCWDClassification.Readable.WanderingModelOrbits
public import MCWDClassification.Readable.IntroGeometricConclusions
/-! # Revised introduction foliation statements

Source: source/MCWD.pdf, Theorems 1.8 and 1.9. Public definitions use
path-connected topological pronged foliations. The proved canonical families
supply harmonicity separately and uniqueness among all singular competitors.
Component identification and covering/orbit conversions stay in this module.
-/
@[expose] public section
open Set Function Filter Topology TopologicalSpace
open scoped Topology Manifold
noncomputable section
namespace MCWDClassificationPalomar

namespace TopologicalImplementation
open MCWDClassification AreaDeficit.Surfaces
section Model
variable (f : ℂ → ℂ) (hf : IsMeromorphic f) {U : Opens ℂ} (hU : IsWanderingDomain f U)
local notation "F" => Implementation.F f hf hU
local notation "V" => Implementation.V f hf hU

theorem modelInitialDomain_eq : V 0 = U :=
  Opens.ext ((Implementation.g f hf).forwardComponent_zero_eq (Implementation.H f hf hU)
    ((Implementation.g f hf).wanderingBasePoint (Implementation.H f hf hU)).property)

theorem contracting_iff (C : SingularFoliation (V 0)) :
    MCWDClassificationPalomar.planeContractingFoliation f (V 0) C ↔
      ∀ a x y, x ∈ (toSurfaceSingularFoliation C).leaf a →
        y ∈ (toSurfaceSingularFoliation C).leaf a →
        Tendsto (fun n => (F).orbitDistance n x y) atTop (𝓝 0) := by
  rw [planeContractingFoliation_iff_intrinsic]
  simp +instances only [modelInitialDomain_eq f hf hU,
    Implementation.modelDistance_eq f hf hU, toSurfaceSingularFoliation]
  rfl

theorem eventuallyIsometric_iff (C : SingularFoliation (V 0)) :
    MCWDClassificationPalomar.planeEventuallyIsometricFoliation f (V 0) C ↔
      ∃ cutoff : ℕ, ∀ a x, x ∈ (toSurfaceSingularFoliation C).leaf a →
        ∀ y, y ∈ (toSurfaceSingularFoliation C).leaf a →
        (F).orbit x cutoff ≠ (F).orbit y cutoff →
        ∃ c : ℝ, 0 < c ∧ ∀ n ≥ cutoff, (F).orbitDistance n x y = c := by
  have eqv (x y : V 0) (n : ℕ) :
      f^[n] x = f^[n] y ↔ (F).orbit x n = (F).orbit y n := by
    rw [← Implementation.modelOrbit_coe f hf hU x n,
      ← Implementation.modelOrbit_coe f hf hU y n]
    exact Subtype.ext_iff.symm
  have hd (x y : V 0) (n : ℕ) :
      orbitDistance f (V 0) n x y = (F).orbitDistance n x y := by
    have he : orbitDistance f (V 0) n (x : ℂ) (y : ℂ) =
        orbitDistance f U n (x : ℂ) (y : ℂ) :=
      congrArg (fun W : Opens ℂ => orbitDistance f W n (x : ℂ) (y : ℂ))
        (modelInitialDomain_eq f hf hU)
    exact he.trans (Implementation.modelDistance_eq f hf hU x y n)
  rw [planeEventuallyIsometricFoliation_iff_intrinsic]
  constructor
  · rintro ⟨N, h⟩
    refine ⟨N, ?_⟩
    intro a x hx y hy hs
    obtain ⟨c, hc, hm⟩ := h a x y hx hy (mt (eqv x y N).mp hs)
    exact ⟨c, hc, fun n hn => (hd x y n).symm.trans (hm n hn)⟩
  · rintro ⟨N, h⟩
    refine ⟨N, ?_⟩
    intro a x y hx hy hs
    obtain ⟨c, hc, hm⟩ := h a x hx y hy (mt (eqv x y N).mpr hs)
    exact ⟨c, hc, fun n hn => (hd x y n).trans (hm n hn)⟩

theorem dynamical_of_sequence
    (C : (n : ℕ) → TopologicalSingularFoliation ((F).U n))
    (hstep : ∀ n a, MapsTo ((F).map n) ((C n).leaf a)
      ((C (n+1)).leaf ((F).map n a))) :
    MCWDClassificationPalomar.planeDynamicalFoliation f (V 0)
      (fromSurfaceSingularFoliation (C 0)) := by
  have hdomain (n : ℕ) : Implementation.forwardDomainOpens f (V 0) n = V n := by
    cases n with
    | zero => rfl
    | succ n =>
      rw [modelInitialDomain_eq f hf hU]
      exact Implementation.forwardDomain_opens_eq f hf hU (n+1)
  apply planeDynamicalFoliation_of_reindexed_family f V
    (fun n => congrArg (fun W : Opens ℂ => (W : Set ℂ)) (hdomain n))
    (fun n => fromSurfaceSingularFoliation (C n))
  intro n a z hz
  obtain ⟨x, ⟨ha, hx, hm⟩, rfl⟩ := hz
  exact ⟨((F).map n ⟨a,ha⟩).property, ((F).map n ⟨x,hx⟩).property,
    hstep n ⟨a,ha⟩ hm⟩

theorem contractingFamilyCanonical
    (hnc : ¬ (F).InfinitesimallyContracting) (hthin : (F).EssentiallyThin) :
    ∃ C : (n : ℕ) → SingularFoliation (V n),
      (∀ n, planeHarmonicFoliation (C n)) ∧
      MCWDClassificationPalomar.planeDynamicalFoliation f (V 0) (C 0) ∧
      MCWDClassificationPalomar.planeContractingFoliation f (V 0) (C 0) ∧
      ∀ E : SingularFoliation (V 0), MCWDClassificationPalomar.planeContractingFoliation f (V 0) E →
        ∀ a, E.leaf a = (C 0).leaf a := by
  obtain ⟨C, hH, hstep, hc⟩ := exists_unique_topological_contracting_foliations F hnc hthin
  refine ⟨fun n => fromSurfaceSingularFoliation (C n),
    fun n => planeHarmonicFoliation_of_potentials _ (hH n),
    dynamical_of_sequence f hf hU C hstep, ?_, ?_⟩
  · apply (contracting_iff f hf hU _).mpr
    intro a x y hx hy
    have heq : (fun n => ((F).shift 0).orbitDistance n x y) =
        (fun n => (F).orbitDistance n x y) :=
      funext (fun n => (F).shift_zero_orbitDistance n x y)
    exact heq ▸ (hc 0).1 a x y hx hy
  · intro E hE
    apply (hc 0).2 (toSurfaceSingularFoliation E)
    intro a x y hx hy
    simpa only [(F).shift_zero_orbitDistance] using
      (contracting_iff f hf hU E).mp hE a x y hx hy

theorem eventuallyIsometricFamilyCanonical
    (hthin : (F).EssentiallyThin) (hiso : (F).InfinitesimallyEventuallyIsometric) :
    ∃ C : (n : ℕ) → SingularFoliation (V n),
      (∀ n, planeHarmonicFoliation (C n)) ∧
      MCWDClassificationPalomar.planeDynamicalFoliation f (V 0) (C 0) ∧
      MCWDClassificationPalomar.planeEventuallyIsometricFoliation f (V 0) (C 0) ∧
      ∀ E : SingularFoliation (V 0), MCWDClassificationPalomar.planeEventuallyIsometricFoliation f (V 0) E →
        ∀ a, E.leaf a = (C 0).leaf a := by
  obtain ⟨C, hH, hIso, hstep, hu⟩ :=
    (F).exists_unique_topological_eventuallyIsometric_foliation_with_uniform_cutoff_of_thin hthin hiso
  refine ⟨fun n => fromSurfaceSingularFoliation (C n),
    fun n => planeHarmonicFoliation_of_potentials _ (hH n),
    dynamical_of_sequence f hf hU C hstep,
    (eventuallyIsometric_iff f hf hU _).mpr hIso, ?_⟩
  intro E hE
  apply hu (toSurfaceSingularFoliation E)
  obtain ⟨N, hN⟩ := (eventuallyIsometric_iff f hf hU E).mp hE
  refine ⟨N, ?_⟩
  intro a x hx y hy hs
  obtain ⟨c, hc, hd⟩ := hN a x hx y hy hs
  exact ⟨c, hc, N, hd⟩

end Model
end TopologicalImplementation
end MCWDClassificationPalomar

namespace MCWDClassificationPalomar.TopologicalImplementation
open MCWDClassification AreaDeficit.Surfaces

theorem initialFamilyTransport
    (f : ℂ → ℂ) (hf : IsMeromorphic f) {U : Opens ℂ} (hU : IsWanderingDomain f U)
    (Φ : (W : Opens ℂ) → SingularFoliation W → Prop)
    (hcan : ∃ C : (n : ℕ) → SingularFoliation (Implementation.V f hf hU n),
      (∀ n, planeHarmonicFoliation (C n)) ∧
      MCWDClassificationPalomar.planeDynamicalFoliation f (Implementation.V f hf hU 0) (C 0) ∧
      Φ (Implementation.V f hf hU 0) (C 0) ∧
      ∀ E : SingularFoliation (Implementation.V f hf hU 0),
        Φ (Implementation.V f hf hU 0) E →
        ∀ a, E.leaf a = (C 0).leaf a) :
    ∃ C : SingularFoliation U,
      planeHarmonicFoliation C ∧ MCWDClassificationPalomar.planeDynamicalFoliation f U C ∧ Φ U C ∧
      ∀ E : SingularFoliation U, Φ U E → ∀ a, E.leaf a = C.leaf a := by
  let Q (W : ℕ → Opens ℂ) : Prop :=
    ∃ C : (n : ℕ) → SingularFoliation (W n),
      (∀ n, planeHarmonicFoliation (C n)) ∧
      MCWDClassificationPalomar.planeDynamicalFoliation f (W 0) (C 0) ∧ Φ (W 0) (C 0) ∧
      ∀ E : SingularFoliation (W 0), Φ (W 0) E → ∀ a, E.leaf a = (C 0).leaf a
  have hV : Implementation.forwardDomainOpens f U = Implementation.V f hf hU :=
    funext (Implementation.forwardDomain_opens_eq f hf hU)
  have h : Q (Implementation.forwardDomainOpens f U) := Eq.mpr (congrArg Q hV) hcan
  obtain ⟨C, hH, hd, hP, hu⟩ := h
  exact ⟨C 0, hH 0, hd, hP, hu⟩

theorem planeTheorem18Public
    (f : ℂ → ℂ) (hf : IsMeromorphic f) {U : Opens ℂ} (hU : IsWanderingDomain f U)
    (hthin : IsEssentiallyThin f U) (hiso : IsInfinitesimallyEventuallyIsometric f U) :
    HasEventualConnectivity f U 2 ∧
    (∀ w : U, Tendsto (fun n => orbitRadius f U n w) atTop (𝓝 0)) ∧
    Tendsto (fun n => surfaceAnnulusModulus (Implementation.forwardDomainOpens f U n)) atTop (𝓝 ⊤) ∧
    ∃ C L : SingularFoliation U,
      MCWDClassificationPalomar.planeDynamicalFoliation f U C ∧ planeHarmonicFoliation C ∧
      MCWDClassificationPalomar.planeContractingFoliation f U C ∧
      (∀ E : SingularFoliation U, MCWDClassificationPalomar.planeContractingFoliation f U E →
        E = C) ∧
      MCWDClassificationPalomar.planeDynamicalFoliation f U L ∧ planeHarmonicFoliation L ∧
      MCWDClassificationPalomar.planeEventuallyIsometricFoliation f U L ∧
      (∀ E : SingularFoliation U, MCWDClassificationPalomar.planeEventuallyIsometricFoliation f U E →
        E = L) := by
  obtain ⟨hc, hr, hm⟩ := Implementation.introEventuallyIsometricGeometry f hf hU hthin hiso
  let g := MCWDClassificationLegacy.meromorphicMap f hf
  have H : g.IsWanderingDomain U := (Implementation.isWanderingDomain_iff f hf U).mp hU
  let F := g.wanderingModel H
  have hthinF : F.EssentiallyThin :=
    (g.wanderingEssentiallyThin_iff H).mp
      ((MCWDClassification.Plain.essentiallyThin_iff f hf H).mp
        ((Implementation.IsEssentiallyThin_iff f hf hU).mp hthin))
  have hisoF : F.InfinitesimallyEventuallyIsometric :=
    (g.wanderingInfinitesimallyEventuallyIsometric_iff H).mp
      ((MCWDClassification.Plain.infinitesimallyEventuallyIsometric_iff f hf H).mp
        ((Implementation.IsInfinitesimallyEventuallyIsometric_iff f hf hU).mp hiso))
  have hnc : ¬ F.InfinitesimallyContracting := by
    intro hcontract
    let z : F.U 0 := Classical.choice inferInstance
    obtain ⟨N, hN⟩ := hisoF
    have hs : Summable (fun n => 1 - F.distortion n z) := by
      apply summable_of_ne_finset_zero (s := Finset.range N)
      intro n hn
      rw [hN n (by simpa only [Finset.mem_range, not_lt] using hn) z, sub_self]
    exact ((not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun n => F.distortion_defect_nonneg n z)).mpr (hcontract z)) hs
  obtain ⟨C, hCH, hCd, hCc, hCu⟩ := initialFamilyTransport f hf hU
    (fun W C => MCWDClassificationPalomar.planeContractingFoliation f W C)
    (contractingFamilyCanonical f hf hU hnc hthinF)
  obtain ⟨L, hLH, hLd, hLi, hLu⟩ := initialFamilyTransport f hf hU
    (fun W L => MCWDClassificationPalomar.planeEventuallyIsometricFoliation f W L)
    (eventuallyIsometricFamilyCanonical f hf hU hthinF hisoF)
  exact ⟨hc, hr, hm, C, L, hCd, hCH, hCc, (fun E hE => SingularFoliation.eq_of_leaf_eq E C (hCu E hE)),
    hLd, hLH, hLi, (fun E hE => SingularFoliation.eq_of_leaf_eq E L (hLu E hE))⟩

theorem planeTheorem19Public
    (f : ℂ → ℂ) (hf : IsMeromorphic f) {U : Opens ℂ} (hU : IsWanderingDomain f U)
    (hthin : IsEssentiallyThin f U) (hsemi : IsInfinitesimallySemiContracting f U) :
    (∀ w : U, Tendsto (fun n => orbitRadius f U n w) atTop (𝓝 0)) ∧
    ∃ (C : SingularFoliation U) (A : ℕ → Opens ℂ) (n₀ : ℕ),
      (∀ n ≥ n₀,
        (A n : Set ℂ) ⊆ Implementation.forwardDomainOpens f U n ∧
        homotopicallyNontrivialIn (A n) (Implementation.forwardDomainOpens f U n) ∧
        IsDoublyConnected (A n) ∧
        f '' (A n : Set ℂ) ⊆ A (n+1) ∧
        IsCoveringMap (Set.rangeFactorization (fun x : A n => f x))) ∧
      Tendsto (fun n => surfaceAnnulusModulus (A n)) atTop (𝓝 ⊤) ∧
      (∀ K : Set ℂ, IsCompact K → K ⊆ U → ∀ᶠ n in atTop,
        f^[n] '' K ⊆ A n) ∧
      MCWDClassificationPalomar.planeDynamicalFoliation f U C ∧ planeHarmonicFoliation C ∧
      MCWDClassificationPalomar.planeContractingFoliation f U C ∧
      (∀ E : SingularFoliation U, MCWDClassificationPalomar.planeContractingFoliation f U E →
        E = C) := by
  obtain ⟨hr, A, n₀, hA, hm, habs⟩ :=
    Implementation.introSemicontractingOpenAnnuli f hf hU hthin hsemi
  let g := MCWDClassificationLegacy.meromorphicMap f hf
  have H : g.IsWanderingDomain U := (Implementation.isWanderingDomain_iff f hf U).mp hU
  let F := g.wanderingModel H
  have hthinF : F.EssentiallyThin :=
    (g.wanderingEssentiallyThin_iff H).mp
      ((MCWDClassification.Plain.essentiallyThin_iff f hf H).mp
        ((Implementation.IsEssentiallyThin_iff f hf hU).mp hthin))
  have hsF : F.InfinitesimallySemiContracting :=
    (g.wanderingInfinitesimallySemiContracting_iff H).mp
      ((MCWDClassification.Plain.infinitesimallySemiContracting_iff f hf H).mp
        ((Implementation.IsInfinitesimallySemiContracting_iff f hf hU).mp hsemi))
  have hnc : ¬ F.InfinitesimallyContracting := by
    intro hc
    let z : F.U 0 := Classical.choice inferInstance
    exact ((not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun n => F.distortion_defect_nonneg n z)).mpr (hc z)) (hsF z).1
  obtain ⟨C, hCH, hCd, hCc, hCu⟩ := initialFamilyTransport f hf hU
    (fun W C => MCWDClassificationPalomar.planeContractingFoliation f W C)
    (contractingFamilyCanonical f hf hU hnc hthinF)
  refine ⟨hr, C, A, n₀, ?_, hm, habs, hCd, hCH, hCc,
    fun E hE => SingularFoliation.eq_of_leaf_eq E C (hCu E hE)⟩
  intro n hn
  obtain ⟨hsub, hloop, hdouble, himage, hcover⟩ := hA n hn
  refine ⟨hsub, ?_, hdouble, himage, hcover⟩
  obtain ⟨x, hx, γ, hγ, hnot⟩ := hloop
  refine ⟨x, hx, γ, ?_, hnot⟩
  rintro z ⟨y, hy, rfl⟩
  exact hγ hy

end MCWDClassificationPalomar.TopologicalImplementation
