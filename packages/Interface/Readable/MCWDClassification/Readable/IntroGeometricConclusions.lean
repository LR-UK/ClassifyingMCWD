module
public import DefinitionSections.SurfaceConformalModels
public import DefinitionSections.Foliations
public import MCWDClassification.Readable.BehaviorCompatibility
public import MCWDClassification.Readable.PlaneAnnulusCarriers
public import MCWDClassification.OpenAbsorbingAnnuli
/-! # Connectivity, injectivity radii and open absorbing annuli for the introduction.

Source: source/MCWD.pdf. This proof adapter contains no plane foliation representation.
-/
@[expose] public section
open Set Function Filter Topology TopologicalSpace MCWDClassification AreaDeficit.Surfaces
open scoped Topology Manifold ContDiff ENNReal BigOperators
noncomputable section
namespace MCWDClassificationPalomar.Implementation

/-- The numerical part of Theorem 1.8, independent of any plane foliation facade. -/
theorem introEventuallyIsometricGeometry
    (f : ℂ → ℂ) (hf : IsMeromorphic f) {U : Opens ℂ} (hU : IsWanderingDomain f U)
    (hthin : IsEssentiallyThin f U) (hiso : IsInfinitesimallyEventuallyIsometric f U) :
    HasEventualConnectivity f U 2 ∧
    (∀ w : U, Tendsto (fun n => orbitRadius f U n w) atTop (𝓝 0)) ∧
    Tendsto (fun n => surfaceAnnulusModulus (Implementation.forwardDomainOpens f U n)) atTop (𝓝 ⊤) := by
  let g := MCWDClassificationLegacy.meromorphicMap f hf
  have H : g.IsWanderingDomain U := (isWanderingDomain_iff f hf U).mp hU
  let V := fun n => g.forwardComponent (g.wanderingBasePoint H) n
  have hV : Implementation.forwardDomainOpens f U = V := funext (forwardDomain_opens_eq f hf hU)
  obtain ⟨hd, hr, hm, _hrest⟩ := MCWDClassificationLegacy.theorem_1_8 f hf H
    ((IsEssentiallyThin_iff f hf hU).mp hthin)
    ((IsInfinitesimallyEventuallyIsometric_iff f hf hU).mp hiso)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨N, hN⟩ := hd
    refine ⟨N, ?_⟩
    intro n hn
    change MCWDClassification.sphereConnectivity (Implementation.forwardDomainOpens f U n : Set ℂ) = 2
    rw [forwardDomain_opens_eq f hf hU n]
    exact MCWDClassification.sphereConnectivity_eq_two_of_isDoublyConnected (V n) (hN n hn)
  · intro w
    simpa only [orbitRadius_eq f hf hU, Subtype.coe_eta] using hr ⟨(w : ℂ), w.property⟩
  · rw [hV]
    exact tendsto_nhds_top_mono' hm
      (fun _ => conformalAnnulusModulus_le_annulusModulus)

/-- The open-annulus part of Theorem 1.9, retaining the existing compact-band
interior construction without a plane foliation representation adapter. -/
theorem introSemicontractingOpenAnnuli
    (f : ℂ → ℂ) (hf : IsMeromorphic f) {U : Opens ℂ} (hU : IsWanderingDomain f U)
    (hthin : IsEssentiallyThin f U) (hsemi : IsInfinitesimallySemiContracting f U) :
    (∀ w : U, Tendsto (fun n => orbitRadius f U n w) atTop (𝓝 0)) ∧
    ∃ (A : ℕ → Opens ℂ) (n₀ : ℕ),
      (∀ n ≥ n₀,
        (A n : Set ℂ) ⊆ Implementation.forwardDomainOpens f U n ∧
        homotopicallyNontrivialSubset {z : Implementation.forwardDomainOpens f U n | (z : ℂ) ∈ A n} ∧
        IsDoublyConnected (A n) ∧
        f '' (A n : Set ℂ) ⊆ A (n+1) ∧
        IsCoveringMap (Set.rangeFactorization (fun x : A n => f x))) ∧
      Tendsto (fun n => surfaceAnnulusModulus (A n)) atTop (𝓝 ⊤) ∧
      (∀ K : Set ℂ, IsCompact K → K ⊆ U → ∀ᶠ n in atTop,
        f^[n] '' K ⊆ A n) := by
  classical
  let g := MCWDClassificationLegacy.meromorphicMap f hf
  have H : g.IsWanderingDomain U := (isWanderingDomain_iff f hf U).mp hU
  let F := g.wanderingModel H
  have hradius : ∀ w : U,
      Tendsto (fun n => orbitRadius f U n w) atTop (𝓝 0) := by
    have h := MCWDClassificationLegacy.theorem_1_9 f hf H
      ((IsEssentiallyThin_iff f hf hU).mp hthin)
      ((IsInfinitesimallySemiContracting_iff f hf hU).mp hsemi)
    intro w
    simpa only [orbitRadius_eq f hf hU, Subtype.coe_eta] using h.1 ⟨(w : ℂ), w.property⟩
  have hV : Implementation.forwardDomainOpens f U =
      (fun n => g.forwardComponent (g.wanderingBasePoint H) n) :=
    funext (forwardDomain_opens_eq f hf hU)
  have hthinF : F.EssentiallyThin :=
    (g.wanderingEssentiallyThin_iff H).mp
      ((MCWDClassification.Plain.essentiallyThin_iff f hf H).mp
        ((IsEssentiallyThin_iff f hf hU).mp hthin))
  have hsF : F.InfinitesimallySemiContracting :=
    (g.wanderingInfinitesimallySemiContracting_iff H).mp
      ((MCWDClassification.Plain.infinitesimallySemiContracting_iff f hf H).mp
        ((IsInfinitesimallySemiContracting_iff f hf hU).mp hsemi))
  have hnc : ¬ F.InfinitesimallyContracting := by
    intro hc
    let z : F.U 0 := Classical.choice inferInstance
    exact ((not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun n => F.distortion_defect_nonneg n z)).mpr (hc z)) (hsF z).1
  let z : F.U 0 := g.wanderingPointEquiv H (g.wanderingBasePoint H) (g.wanderingBasePoint H)
  obtain ⟨P⟩ := nonempty_preferredDiscLift F z
  obtain ⟨A,n₀,hA,hm,habs⟩ := P.exists_open_absorbing_annuli hnc hthinF
  have hAnnuli :
      ∃ (A : (n : ℕ) → Opens (Implementation.forwardDomainOpens f U n)) (n₀ : ℕ),
        (∀ n ≥ n₀,
          homotopicallyNontrivialSubset (A n : Set (Implementation.forwardDomainOpens f U n)) ∧
          IsDoublyConnected (A n) ∧
          (fun x : Implementation.forwardDomainOpens f U n => f x) '' (A n : Set (Implementation.forwardDomainOpens f U n)) ⊆
            ((↑) : Implementation.forwardDomainOpens f U (n+1) → ℂ) '' (A (n+1) : Set (Implementation.forwardDomainOpens f U (n+1))) ∧
          IsCoveringMap (Set.rangeFactorization (fun x : A n => f (x : Implementation.forwardDomainOpens f U n)))) ∧
        Tendsto (fun n => surfaceAnnulusModulus (A n)) atTop (𝓝 ⊤) ∧
        (∀ K : Set ℂ, IsCompact K → K ⊆ U → ∀ᶠ n in atTop,
          f^[n] '' K ⊆ ((↑) : Implementation.forwardDomainOpens f U n → ℂ) '' (A n : Set (Implementation.forwardDomainOpens f U n))) := by
    rw [hV]
    refine ⟨A,n₀,?_,?_,?_⟩
    · intro n hn
      obtain ⟨hess,hd,hmap,hcov,_hreg⟩ := hA n hn
      refine ⟨hess,isDoublyConnected_iff.mpr hd,?_,?_⟩
      · rintro _ ⟨x,hx,rfl⟩
        exact ⟨F.map n x,hmap hx,rfl⟩
      · exact covering_rangeFactorization_coe (fun x : A n => F.map n x) hcov
    · exact tendsto_nhds_top_mono' hm
        (fun _ => conformalAnnulusModulus_le_annulusModulus)
    · intro K hK hKU
      let K' : Set U := ((↑) : U → ℂ) ⁻¹' K
      have hK' : IsCompact K' := by
        apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
        have heq : ((↑) : U → ℂ) '' K' = K := by
          ext x
          constructor
          · rintro ⟨a,ha,rfl⟩
            exact ha
          · intro hx
            exact ⟨⟨x,hKU hx⟩,hx,rfl⟩
        rw [heq]
        exact hK
      let e : U → F.U 0 := g.wanderingPointEquiv H (g.wanderingBasePoint H)
      have he : Continuous e :=
        (continuous_subtype_val : Continuous (fun w : U => (w : ℂ))).subtype_mk _
      filter_upwards [habs (e '' K') (hK'.image he)] with n hn
      rintro _ ⟨x,hx,rfl⟩
      let a : U := ⟨x,hKU hx⟩
      exact ⟨F.orbit (e a) n,hn (mem_image_of_mem e hx),g.wanderingModel_orbit_coe H a n⟩

  obtain ⟨B, n₀, hB, hm, habs⟩ := hAnnuli
  let A : ℕ → Opens ℂ := fun n => ambientOpen (Implementation.forwardDomainOpens f U n) (B n)
  refine ⟨hradius, A, n₀, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨hnon, hd, hmap, hcover⟩ := hB n hn
    refine ⟨?_, ?_, ?_, ?_, ambientOpen_covering _ _ f hcover⟩
    · rintro z ⟨x, _, rfl⟩
      exact x.property
    · have he : {z : Implementation.forwardDomainOpens f U n | (z : ℂ) ∈ A n} = (B n : Set (Implementation.forwardDomainOpens f U n)) := by
        ext z
        constructor
        · rintro ⟨x, hx, heq⟩
          have hxz : x = z := Subtype.ext heq
          exact hxz ▸ hx
        · intro hz
          exact ⟨z, hz, rfl⟩
      rw [he]
      exact hnon
    · obtain ⟨e⟩ := hd
      exact ⟨(ambientOpenHomeomorph (Implementation.forwardDomainOpens f U n) (B n)).symm.trans e⟩
    · rintro y ⟨x, hx, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hx
      exact hmap (mem_image_of_mem (fun z : Implementation.forwardDomainOpens f U n => f z) hz)
  · exact tendsto_nhds_top_mono' hm
      (fun n => ambientOpen_annulusModulus_le (Implementation.forwardDomainOpens f U n) (B n))
  · exact habs

end MCWDClassificationPalomar.Implementation
