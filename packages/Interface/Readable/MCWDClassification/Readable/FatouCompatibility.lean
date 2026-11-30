module
public import MCWDClassification.Readable.IntroductionData
public import MCWDClassification.Readable.PublicBaseline
public import MCWDClassification.Readable.CompactOpenFatou

@[expose] public section
noncomputable section
open Set Function Filter Topology TopologicalSpace
namespace MCWDClassificationPalomar.Implementation

theorem fatouSet_eq (f : ℂ → ℂ) (hf : IsMeromorphic f) :
    fatouSet f = MCWDClassificationLegacy.fatouSet f := by
  calc
    fatouSet f = MCWDClassification.compactOpenFatouSet f := by
      ext z
      constructor
      · rintro ⟨V,hV,hz,hiter,hcompact⟩
        exact ⟨⟨V,hV⟩,hz,hiter,hcompact⟩
      · rintro ⟨V,hz,hiter,hcompact⟩
        exact ⟨V,V.isOpen,hz,hiter,hcompact⟩
    _ = MCWDClassificationLegacy.fatouSet f :=
      MCWDClassification.compactOpenFatouSet_eq
        (MCWDClassificationLegacy.meromorphicMap f hf)


theorem juliaSet_eq (f : ℂ → ℂ) (hf : IsMeromorphic f) :
    juliaSet f = MCWDClassificationLegacy.juliaSet f := by
  unfold juliaSet MCWDClassificationLegacy.juliaSet
  rw [fatouSet_eq f hf]

theorem fatouComponent_eq (f : ℂ → ℂ) (hf : IsMeromorphic f) (z : ℂ) :
    fatouComponent f z = MCWDClassificationLegacy.fatouComponent f z := by
  unfold fatouComponent MCWDClassificationLegacy.fatouComponent
  rw [fatouSet_eq f hf]

theorem isWanderingDomain_iff (f : ℂ → ℂ) (hf : IsMeromorphic f) (U : Set ℂ) :
    IsWanderingDomain f U ↔ MCWDClassificationLegacy.IsWanderingDomain f U := by
  simp only [IsWanderingDomain,MCWDClassificationLegacy.IsWanderingDomain,
    IsFatouComponent,MCWDClassificationLegacy.IsFatouComponent,
    fatouSet_eq f hf,fatouComponent_eq f hf]

/-- The public compact-open normality condition is local, so its Fatou set is open. -/
theorem fatouSet_isOpen (f : ℂ → ℂ) : IsOpen (fatouSet f) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro z ⟨V, hV, hz, hv, hc⟩
  exact ⟨V, fun w hw => ⟨V, hV, hw, hv, hc⟩, hV, hz⟩

/-- Public Fatou components have their ordinary open-domain topology. -/
theorem fatouComponent_isOpen (f : ℂ → ℂ) (z : ℂ) :
    IsOpen (fatouComponent f z) :=
  (fatouSet_isOpen f).connectedComponentIn

/-- Bundle the already open wandering component only at the proof interface. -/
theorem wanderingDomain_isOpen (f : ℂ → ℂ) {U : Set ℂ}
    (hU : IsWanderingDomain f U) : IsOpen U := by
  obtain ⟨z, _hz, rfl⟩ := hU.1
  exact fatouComponent_isOpen f z

/-- The open subtype carrier required by the intrinsic manifold API. Its
underlying set is definitionally the public forward domain. -/
def forwardDomainOpens (f : ℂ → ℂ) (U : Opens ℂ) (n : ℕ) : Opens ℂ :=
  ⟨MCWDClassificationPalomar.forwardDomain f U n, by
    cases n with
    | zero => exact U.isOpen
    | succ n =>
      apply isOpen_iUnion
      intro z
      apply isOpen_iUnion
      intro hz
      exact fatouComponent_isOpen f (f^[n+1] z)⟩

theorem forwardDomain_eq_canonical (f : ℂ → ℂ) (hf : IsMeromorphic f)
    {U : Opens ℂ} (hU : IsWanderingDomain f U) (n : ℕ) :
    let g := MCWDClassificationLegacy.meromorphicMap f hf
    let H : g.IsWanderingDomain U := (isWanderingDomain_iff f hf U).mp hU
    (Implementation.forwardDomainOpens f U n : Set ℂ) = (g.forwardComponent (g.wanderingBasePoint H) n : Set ℂ) := by
  cases n with
  | zero =>
    exact ((MCWDClassificationLegacy.meromorphicMap f hf).forwardComponent_zero_eq
      ((isWanderingDomain_iff f hf U).mp hU)
      ((MCWDClassificationLegacy.meromorphicMap f hf).wanderingBasePoint
        ((isWanderingDomain_iff f hf U).mp hU)).property).symm
  | succ n =>
    let g := MCWDClassificationLegacy.meromorphicMap f hf
    have H : g.IsWanderingDomain U := (isWanderingDomain_iff f hf U).mp hU
    let z₀ := g.wanderingBasePoint H
    have he (z : ℂ) (hz : z ∈ U) :
        fatouComponent f ((f^[(n+1)]) z) = (g.forwardComponent z₀ (n+1) : Set ℂ) := by
      rw [fatouComponent_eq f hf]
      change g.fatouComponent ((g.representative^[(n+1)]) z) =
        g.fatouComponent ((g.representative^[(n+1)]) z₀)
      have h0 : g.fatouComponent (z₀ : ℂ) = U :=
        g.forwardComponent_zero_eq H z₀.property
      have hz₀ : (z₀ : ℂ) ∈ g.fatouSet := H.1.subset_fatouSet z₀.property
      have him := g.iterate_image_fatouComponent_subset H.nonconstant hz₀ (n+1)
        (show (g.representative^[(n+1)]) z ∈
          (g.representative^[(n+1)]) '' g.fatouComponent z₀ from
            ⟨z,h0.symm ▸ hz,rfl⟩)
      exact (connectedComponentIn_eq him).symm
    change (⋃ z ∈ U, fatouComponent f ((f^[(n+1)]) z)) = _
    ext x
    constructor
    · intro hx
      obtain ⟨z,hz,hx⟩ := mem_iUnion₂.mp hx
      exact he z hz ▸ hx
    · intro hx
      exact mem_iUnion₂.mpr ⟨z₀,z₀.property,(he z₀ z₀.property).symm ▸ hx⟩

theorem forwardDomain_eq (f : ℂ → ℂ) (hf : IsMeromorphic f)
    {U : Opens ℂ} (hU : IsWanderingDomain f U) (n : ℕ) :
    (Implementation.forwardDomainOpens f U n : Set ℂ) = MCWDClassificationLegacy.forwardDomain f U n := by
  rw [forwardDomain_eq_canonical f hf hU n]
  exact (MCWDClassification.Plain.forwardDomain_eq f hf
    ((isWanderingDomain_iff f hf U).mp hU) n).symm

theorem forwardDomain_zero (f : ℂ → ℂ) (U : Opens ℂ) :
    (Implementation.forwardDomainOpens f U 0 : Set ℂ) = U := rfl

end MCWDClassificationPalomar.Implementation
