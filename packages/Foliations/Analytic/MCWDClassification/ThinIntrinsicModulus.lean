module
public import MCWDClassification.IntrinsicAnnulusModulus
public import MCWDClassification.ThinEventualConformalModulus

@[expose] public section
open Set Filter Topology
open scoped ENNReal
noncomputable section
namespace MCWDClassification

/-- For a thin infinitesimally eventually-isometric system, the intrinsic
moduli tend to infinity, including the punctured-disc alternative. -/
theorem thin_eventually_isometric_intrinsic_modulus_tendsto_top
    (F : HyperbolicSystem) (hF : F.InfinitesimallyEventuallyIsometric)
    (hthin : F.EssentiallyThin) :
    Tendsto (fun n => conformalAnnulusModulus (F.U n)) atTop (𝓝 ⊤) := by
  rcases thin_eventually_isometric_conformal_modulus_alternatives F hF hthin with
    ⟨N, hN⟩ | ⟨N, r, hr, hlim⟩
  · apply (tendsto_add_atTop_iff_nat N).mp
    have heq : (fun n => conformalAnnulusModulus (F.U (n + N))) =
        (fun _ : ℕ => (⊤ : ℝ≥0∞)) := by
      funext n
      exact conformalAnnulusModulus_eq_top_of_puncturedDisc (hN n)
    rw [heq]
    exact tendsto_const_nhds
  · apply (tendsto_add_atTop_iff_nat N).mp
    have h := ENNReal.tendsto_ofReal_atTop.comp hlim
    apply h.congr'
    apply Eventually.of_forall
    intro n
    exact (conformalAnnulusModulus_eq_of_positive_model (r n)
      (hr n).1 (hr n).2.1 (hr n).2.2).symm

/-- The late surfaces admit actual conformal annulus models and their
coordinate-independent extended moduli diverge. -/
theorem thin_eventually_isometric_conformal_annuli_intrinsic_modulus
    (F : HyperbolicSystem) (hF : F.InfinitesimallyEventuallyIsometric)
    (hthin : F.EssentiallyThin) :
    (∃ N : ℕ, ∀ n, ∃ r : ℝ,
      0 ≤ r ∧ r < 1 ∧ HasConformalRoundAnnulusModel (F.U (n + N)) r) ∧
    Tendsto (fun n => conformalAnnulusModulus (F.U n)) atTop (𝓝 ⊤) := by
  refine ⟨?_, thin_eventually_isometric_intrinsic_modulus_tendsto_top F hF hthin⟩
  rcases thin_eventually_isometric_conformal_modulus_alternatives F hF hthin with
    ⟨N, hN⟩ | ⟨N, r, hr, _⟩
  · exact ⟨N, fun n => ⟨0, le_rfl, zero_lt_one, hN n⟩⟩
  · exact ⟨N, fun n => ⟨r n, (hr n).1.le, (hr n).2.1, (hr n).2.2⟩⟩

end MCWDClassification
