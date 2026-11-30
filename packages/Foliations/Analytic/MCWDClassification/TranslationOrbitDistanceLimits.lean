module
public import MCWDClassification.SystemGeometricDistanceLimits
public import MCWDClassification.TranslationOrbitLevels

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Orbits in the paper's strip/half-plane translation models are closed:
the conjugating coordinate identifies them with imaginary-coordinate levels. -/
theorem translation_model_orbit_isClosed
    (H : ClosedSubgroup DiscAut) (Ω : Set ℂ)
    (hconj : ConformallyConjugateToTranslations H Ω) (b : unitDisc) :
    IsClosed {a : unitDisc | ∃ γ : H, γ.val.val b = a} := by
  obtain ⟨φ, _, hinj, _, htrans, hfull⟩ :=
    exists_full_holomorphic_translation_coordinate H Ω hconj
  have heq : {a : unitDisc | ∃ γ : H, γ.val.val b = a} =
      {a | (φ a).im = (φ b).im} := by
    ext a
    exact (imaginary_eq_iff_translation_orbit H φ hinj htrans hfull b a).symm.trans eq_comm
  rw [heq]
  exact isClosed_eq (Complex.continuous_im.comp φ.continuous) continuous_const

/-- The same-limit-orbit contraction criterion at lines 873--875. The
preceding geometric convergence of covering fibres is still explicit;
closedness of the limit orbit is proved from the actual translation model. -/
theorem orbitDistance_tendsto_zero_iff_same_translation_orbit
    (F : HyperbolicSystem) (z w : F.U 0) (p : ∀ n, DiscCover (F.U n))
    (x : ℕ → unitDisc) (a b : unitDisc)
    (hproj : ∀ n, (p n).projection (x n) = F.orbit z n)
    (hx : Tendsto x atTop (𝓝 a))
    (H : ClosedSubgroup DiscAut) (Ω : Set ℂ)
    (hconj : ConformallyConjugateToTranslations H Ω)
    (hgeo : GeometricallyConverges
      (fun n => {v | (p n).projection v = F.orbit w n})
      {v | ∃ γ : H, γ.val.val b = v}) :
    Tendsto (fun n => F.orbitDistance n z w) atTop (𝓝 0) ↔
      ∃ γ : H, γ.val.val b = a := by
  have hne : ({v | ∃ γ : H, γ.val.val b = v} : Set unitDisc).Nonempty := by
    refine ⟨b, 1, ?_⟩
    rfl
  exact orbitDistance_tendsto_zero_iff_mem_geometric_fibre_limit F z w p x a hproj hx
    _ hne (translation_model_orbit_isClosed H Ω hconj b) hgeo

end MCWDClassification
