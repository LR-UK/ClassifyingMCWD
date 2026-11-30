module
public import MCWDClassification.BlaschkeModelRealisedCoverings
public import TauCeti.Analysis.Complex.Conformal.Inverse.Function

@[expose] public section
open Set Metric Function
open scoped Topology
noncomputable section
namespace MCWDClassification.BlaschkeModelRealisation
variable {D : ModelInfiniteHoleData}

/-- The actual source coordinate of a point in the realised plane. On the
nth realised component it has values in the original source domain U_n. -/
def inverseCoordinate (R : BlaschkeModelRealisation D) (n : ℕ) (w : ℂ) : ℂ :=
  R.coordinate.symm w - WanderingDynamics.discCentre n

@[simp] theorem inverseCoordinate_translation (R : BlaschkeModelRealisation D)
    (n : ℕ) (z : ℂ) : R.inverseCoordinate n (R.coordinate (modelTranslation n z)) = z := by
  change R.coordinate.symm (R.coordinate (z + WanderingDynamics.discCentre n)) -
    WanderingDynamics.discCentre n = z
  rw [R.coordinate.symm_apply_apply, add_sub_cancel_right]

theorem inverseCoordinate_injective (R : BlaschkeModelRealisation D) (n : ℕ) :
    Injective (R.inverseCoordinate n) := by
  intro x y h
  apply R.coordinate.symm.injective
  exact sub_left_injective h

theorem inverseCoordinate_mem (R : BlaschkeModelRealisation D) (n : ℕ)
    {w : ℂ} (hw : w ∈ R.domain n) : R.inverseCoordinate n w ∈ D.domain n := by
  obtain ⟨a, ⟨z, hz, rfl⟩, rfl⟩ := hw
  simpa only [inverseCoordinate_translation] using hz

/-- Complex holomorphicity is retained from the cited realisation theorem,
not inferred solely from Mathlib's real conformality predicate. -/
theorem differentiableOn_coordinate (R : BlaschkeModelRealisation D) (n : ℕ) :
    DifferentiableOn ℂ (R.coordinate : ℂ → ℂ) (D.translatedDomain n) := by
  intro z hz
  have hzK : z ∈ D.translatedCompact n := by
    rw [← D.interior_translatedCompact n] at hz
    exact interior_subset hz
  exact (R.holomorphic_on_compacts n z hzK).differentiableWithinAt

/-- Reuse Tau Ceti's inverse-function theorem on the actual open component. -/
theorem differentiableOn_inverseCoordinate (R : BlaschkeModelRealisation D) (n : ℕ) :
    DifferentiableOn ℂ (R.inverseCoordinate n) (R.domain n) := by
  have hInv := (R.differentiableOn_coordinate n).invFunOn
    (D.isOpen_translatedDomain n) R.coordinate.injective.injOn
  have hsymm : DifferentiableOn ℂ (R.coordinate.symm : ℂ → ℂ) (R.domain n) := by
    apply hInv.congr
    rintro w ⟨z, hz, rfl⟩
    rw [R.coordinate.symm_apply_apply]
    exact (R.coordinate.injective.injOn.leftInvOn_invFunOn hz).symm
  exact hsymm.sub (differentiableOn_const _)

/-- Source coordinates conjugate the actual meromorphic restrictions to
the exact Blaschke maps from Proposition7.1. -/
theorem inverseCoordinate_map (R : BlaschkeModelRealisation D) (n : ℕ)
    {w : ℂ} (hw : w ∈ R.domain n) :
    modelBlaschkeEval (D.parameter n) (R.inverseCoordinate n w) =
      R.inverseCoordinate (n + 1) (R.map.representative w) := by
  obtain ⟨a, ⟨z, hz, rfl⟩, rfl⟩ := hw
  rw [R.conjugacy n _ ⟨z, subset_closure hz, rfl⟩, D.translatedBlaschke_apply_translation]
  simp only [inverseCoordinate_translation]

@[simp] theorem inverseCoordinate_basePoint (R : BlaschkeModelRealisation D) (n : ℕ) :
    R.inverseCoordinate n (R.basePoint n) = 0 := R.inverseCoordinate_translation n 0

@[simp] theorem map_basePoint (R : BlaschkeModelRealisation D) (n : ℕ) :
    R.map.representative (R.basePoint n) = R.basePoint (n + 1) := by
  change R.map.representative (R.coordinate (modelTranslation n 0)) = _
  rw [R.conjugacy n _ ⟨0, subset_closure (D.zero_mem_domain n), rfl⟩,
    D.translatedBlaschke_apply_translation, modelBlaschkeEval_zero]
  rfl

@[simp] theorem iterate_basePoint (R : BlaschkeModelRealisation D) (n : ℕ) :
    (R.map.representative^[n]) (R.basePoint 0) = R.basePoint n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, R.map_basePoint]

end MCWDClassification.BlaschkeModelRealisation
