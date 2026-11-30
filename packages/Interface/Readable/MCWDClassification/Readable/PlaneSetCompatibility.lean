module
public import MCWDClassification.Readable.BehaviorCompatibility

/-! Set-based entry points for the proof library's open-domain adapters.
A wandering Fatou component is open; that proof is bundled only here. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology TopologicalSpace
namespace MCWDClassificationPalomar.Implementation

theorem initialDistance_eq_set (f : ℂ → ℂ) (hf : IsMeromorphic f)
    {U : Set ℂ} (hU : IsWanderingDomain f U) (z w : U) :
    hyperbolicDistance U z w = MCWDClassificationLegacy.orbitDistance f U 0 z w := by
  exact initialDistance_eq f hf (U := ⟨U, wanderingDomain_isOpen f hU⟩) hU z w

theorem orbitLambda_eq_set (f : ℂ → ℂ) (hf : IsMeromorphic f)
    {U : Set ℂ} (hU : IsWanderingDomain f U) (n : ℕ) (z : U) :
    orbitLambda f U n z = MCWDClassificationLegacy.orbitLambda f U n z := by
  exact orbitLambda_eq f hf (U := ⟨U, wanderingDomain_isOpen f hU⟩) hU n z

theorem orbitRadius_eq_set (f : ℂ → ℂ) (hf : IsMeromorphic f)
    {U : Set ℂ} (hU : IsWanderingDomain f U) (n : ℕ) (z : U) :
    orbitRadius f U n z = MCWDClassificationLegacy.orbitRadius f U n z := by
  exact orbitRadius_eq f hf (U := ⟨U, wanderingDomain_isOpen f hU⟩) hU n z

theorem IsInfinitesimallyContracting_iff_set (f : ℂ → ℂ) (hf : IsMeromorphic f)
    {U : Set ℂ} (hU : IsWanderingDomain f U) :
    IsInfinitesimallyContracting f U ↔
      MCWDClassificationLegacy.IsInfinitesimallyContracting f U := by
  exact IsInfinitesimallyContracting_iff f hf (U := ⟨U, wanderingDomain_isOpen f hU⟩) hU

theorem IsInfinitesimallySemiContracting_iff_set (f : ℂ → ℂ) (hf : IsMeromorphic f)
    {U : Set ℂ} (hU : IsWanderingDomain f U) :
    IsInfinitesimallySemiContracting f U ↔
      MCWDClassificationLegacy.IsInfinitesimallySemiContracting f U := by
  exact IsInfinitesimallySemiContracting_iff f hf (U := ⟨U, wanderingDomain_isOpen f hU⟩) hU

theorem IsInfinitesimallyEventuallyIsometric_iff_set (f : ℂ → ℂ) (hf : IsMeromorphic f)
    {U : Set ℂ} (hU : IsWanderingDomain f U) :
    IsInfinitesimallyEventuallyIsometric f U ↔
      MCWDClassificationLegacy.IsInfinitesimallyEventuallyIsometric f U := by
  exact IsInfinitesimallyEventuallyIsometric_iff f hf (U := ⟨U, wanderingDomain_isOpen f hU⟩) hU

theorem IsEssentiallyThin_iff_set (f : ℂ → ℂ) (hf : IsMeromorphic f)
    {U : Set ℂ} (hU : IsWanderingDomain f U) :
    IsEssentiallyThin f U ↔ MCWDClassificationLegacy.IsEssentiallyThin f U := by
  exact IsEssentiallyThin_iff f hf (U := ⟨U, wanderingDomain_isOpen f hU⟩) hU

theorem IsEssentiallyThick_iff_set (f : ℂ → ℂ) (hf : IsMeromorphic f)
    {U : Set ℂ} (hU : IsWanderingDomain f U) :
    IsEssentiallyThick f U ↔ MCWDClassificationLegacy.IsEssentiallyThick f U := by
  exact IsEssentiallyThick_iff f hf (U := ⟨U, wanderingDomain_isOpen f hU⟩) hU

theorem IsGloballyContracting_iff_set (f : ℂ → ℂ) (hf : IsMeromorphic f)
    {U : Set ℂ} (hU : IsWanderingDomain f U) :
    IsGloballyContracting f U ↔ MCWDClassificationLegacy.IsGloballyContracting f U := by
  exact IsGloballyContracting_iff f hf (U := ⟨U, wanderingDomain_isOpen f hU⟩) hU

theorem IsGloballySemiContracting_iff_set (f : ℂ → ℂ) (hf : IsMeromorphic f)
    {U : Set ℂ} (hU : IsWanderingDomain f U) :
    IsGloballySemiContracting f U ↔ MCWDClassificationLegacy.IsGloballySemiContracting f U := by
  exact IsGloballySemiContracting_iff f hf (U := ⟨U, wanderingDomain_isOpen f hU⟩) hU

theorem IsGloballyEventuallyIsometric_iff_set (f : ℂ → ℂ) (hf : IsMeromorphic f)
    {U : Set ℂ} (hU : IsWanderingDomain f U) :
    IsGloballyEventuallyIsometric f U ↔
      MCWDClassificationLegacy.IsGloballyEventuallyIsometric f U := by
  exact IsGloballyEventuallyIsometric_iff f hf (U := ⟨U, wanderingDomain_isOpen f hU⟩) hU

theorem IsLocallyEventuallyIsometric_iff_set (f : ℂ → ℂ) (hf : IsMeromorphic f)
    {U : Set ℂ} (hU : IsWanderingDomain f U) :
    IsLocallyEventuallyIsometric f U ↔
      MCWDClassificationLegacy.IsLocallyEventuallyIsometric f U := by
  exact IsLocallyEventuallyIsometric_iff f hf (U := ⟨U, wanderingDomain_isOpen f hU⟩) hU

theorem IsBimodal_iff_set (f : ℂ → ℂ) (hf : IsMeromorphic f)
    {U : Set ℂ} (hU : IsWanderingDomain f U) :
    IsBimodal f U ↔ MCWDClassificationLegacy.IsBimodal f U := by
  exact IsBimodal_iff f hf (U := ⟨U, wanderingDomain_isOpen f hU⟩) hU

theorem IsTrimodal_iff_set (f : ℂ → ℂ) (hf : IsMeromorphic f)
    {U : Set ℂ} (hU : IsWanderingDomain f U) :
    IsTrimodal f U ↔ MCWDClassificationLegacy.IsTrimodal f U := by
  exact IsTrimodal_iff f hf (U := ⟨U, wanderingDomain_isOpen f hU⟩) hU

theorem HasEventualConnectivity_iff_set (f : ℂ → ℂ) (hf : IsMeromorphic f)
    {U : Set ℂ} (hU : IsWanderingDomain f U) (c : ℕ∞) :
    HasEventualConnectivity f U c ↔ MCWDClassificationLegacy.HasEventualConnectivity f U c := by
  exact HasEventualConnectivity_iff f hf (U := ⟨U, wanderingDomain_isOpen f hU⟩) hU c

end MCWDClassificationPalomar.Implementation
