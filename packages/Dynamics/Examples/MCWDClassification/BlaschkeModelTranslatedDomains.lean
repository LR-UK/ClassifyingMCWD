module
public import MCWDClassification.BlaschkeModelCompactBoundary
public import MCWDClassification.BlaschkeModelDomainConnectedness
public import MCWDClassification.External.WanderingDynamics.BlaschkeModelGeometry

@[expose] public section
open Set Metric Filter Function
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- The source translation T_n(z)=z+4n, using the existing WanderingDynamics
centres so its model-neighbourhood geometry can be reused verbatim. -/
def modelTranslation (n : ℕ) : ℂ ≃ₜ ℂ :=
  Homeomorph.addRight (WanderingDynamics.discCentre n)

namespace ModelInfiniteHoleData

/-- The same actual degree-two Blaschke products as in Proposition 7.1. -/
def blaschke (D : ModelInfiniteHoleData) (n : ℕ) : FunctionTheory.FiniteBlaschkeProduct :=
  modelBlaschke (D.parameter n) (by
    simpa only [abs_of_pos (D.parameter_mem n).1] using (D.parameter_mem n).2)

@[simp] theorem blaschke_eval (D : ModelInfiniteHoleData) (n : ℕ) (z : ℂ) :
    (D.blaschke n).eval z = modelBlaschkeEval (D.parameter n) z :=
  modelBlaschke_eval _ _ _

/-- The translated open source domains in the Theorem 1.6 proof. -/
def translatedDomain (D : ModelInfiniteHoleData) (n : ℕ) : Set ℂ :=
  modelTranslation n '' D.domain n

/-- The compact sets X_n in the source, equivalently the closures of the
translated domains. -/
def translatedCompact (D : ModelInfiniteHoleData) (n : ℕ) : Set ℂ :=
  modelTranslation n '' closure (D.domain n)

theorem translatedCompact_eq_closure (D : ModelInfiniteHoleData) (n : ℕ) :
    D.translatedCompact n = closure (D.translatedDomain n) := by
  exact (modelTranslation n).image_closure _

theorem interior_translatedCompact (D : ModelInfiniteHoleData) (n : ℕ) :
    interior (D.translatedCompact n) = D.translatedDomain n := by
  change interior (modelTranslation n '' closure (D.domain n)) = modelTranslation n '' D.domain n
  rw [← (modelTranslation n).image_interior, D.interior_closure_domain n]

theorem isCompact_translatedCompact (D : ModelInfiniteHoleData) (n : ℕ) :
    IsCompact (D.translatedCompact n) :=
  (D.isCompact_closure_domain n).image (modelTranslation n).continuous

theorem isOpen_translatedDomain (D : ModelInfiniteHoleData) (n : ℕ) :
    IsOpen (D.translatedDomain n) := (modelTranslation n).isOpenMap _ (D.isOpen_domain n)

theorem isConnected_translatedDomain (D : ModelInfiniteHoleData) (n : ℕ) :
    IsConnected (D.translatedDomain n) :=
  (D.isConnected_domain n).image _ (modelTranslation n).continuous.continuousOn

theorem translatedCompact_subset_modelClosedDisc (D : ModelInfiniteHoleData) (n : ℕ) :
    D.translatedCompact n ⊆ WanderingDynamics.modelClosedDisc n := by
  rintro z ⟨w, hw, rfl⟩
  change dist (w + WanderingDynamics.discCentre n) (WanderingDynamics.discCentre n) ≤ 1
  rw [dist_eq_norm, add_sub_cancel_right]
  exact
    mem_closedBall_zero_iff.mp (D.closure_domain_subset_closedBall n hw)

theorem translatedCompacts_disjoint (D : ModelInfiniteHoleData) :
    Pairwise (fun i j => Disjoint (D.translatedCompact i) (D.translatedCompact j)) :=
  fun i j hij => (WanderingDynamics.modelClosedDisc_pairwise_disjoint hij).mono
    (D.translatedCompact_subset_modelClosedDisc i) (D.translatedCompact_subset_modelClosedDisc j)

theorem translatedCompacts_escape (D : ModelInfiniteHoleData) :
    ∀ R : ℝ, ∀ᶠ n in atTop, ∀ z ∈ D.translatedCompact n, R < ‖z‖ := by
  intro R
  filter_upwards [WanderingDynamics.modelClosedDisc_escape R] with n hn z hz
  exact hn z (D.translatedCompact_subset_modelClosedDisc n hz)

theorem translatedBlaschke_apply_translation (D : ModelInfiniteHoleData) (n : ℕ) (z : ℂ) :
    WanderingDynamics.translatedBlaschke D.blaschke n (modelTranslation n z) =
      modelTranslation (n + 1) (modelBlaschkeEval (D.parameter n) z) := by
  change (D.blaschke n).eval ((z + WanderingDynamics.discCentre n) -
    WanderingDynamics.discCentre n) + WanderingDynamics.discCentre (n + 1) = _
  rw [add_sub_cancel_right, D.blaschke_eval]
  rfl

theorem mapsTo_translatedCompact (D : ModelInfiniteHoleData) (n : ℕ) :
    MapsTo (WanderingDynamics.translatedBlaschke D.blaschke n)
      (D.translatedCompact n) (D.translatedCompact (n + 1)) := by
  rintro z ⟨w, hw, rfl⟩
  exact ⟨modelBlaschkeEval (D.parameter n) w, D.mapsTo_closure_domain n hw,
    (D.translatedBlaschke_apply_translation n w).symm⟩

theorem mapsTo_frontier_translatedCompact (D : ModelInfiniteHoleData) (n : ℕ) :
    MapsTo (WanderingDynamics.translatedBlaschke D.blaschke n)
      (frontier (D.translatedCompact n)) (frontier (D.translatedCompact (n + 1))) := by
  intro z hz
  change z ∈ frontier (modelTranslation n '' closure (D.domain n)) at hz
  rw [← (modelTranslation n).image_frontier] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  change _ ∈ frontier (modelTranslation (n + 1) '' closure (D.domain (n + 1)))
  rw [← (modelTranslation (n + 1)).image_frontier]
  exact ⟨modelBlaschkeEval (D.parameter n) w, D.mapsTo_frontier_closure_domain n hw,
    (D.translatedBlaschke_apply_translation n w).symm⟩

/-- Reuse the existing translated-Blaschke neighbourhood theorem, with
inclusion restricted to the actual multiply connected compact sets. -/
theorem exists_translated_model_neighbourhoods (D : ModelInfiniteHoleData) :
    ∃ Ω : ℕ → Set ℂ,
      (∀ n, IsOpen (Ω n)) ∧ (∀ n, D.translatedCompact n ⊆ Ω n) ∧
      (∀ n, FunctionTheory.IsHolomorphicFunctionOn (Ω n)
        (fun z => WanderingDynamics.translatedBlaschke D.blaschke n z)) ∧
      ∀ n, IsOpenMap (fun z : Ω n => WanderingDynamics.translatedBlaschke D.blaschke n z) := by
  obtain ⟨Ω, hΩ, hinc, hhol, hopen, _, _⟩ :=
    WanderingDynamics.exists_blaschke_model_domains D.blaschke
  exact ⟨Ω, hΩ, fun n => (D.translatedCompact_subset_modelClosedDisc n).trans (hinc n),
    hhol, hopen⟩

end ModelInfiniteHoleData
end MCWDClassification
