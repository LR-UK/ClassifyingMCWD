module
public import MCWDClassification.ClosedDiscGroupOrbits
public import MCWDClassification.ImaginaryCoordinateNonconstant

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- A holomorphic disc map contained in one translation-model orbit is
constant: its injective holomorphic coordinate has constant imaginary part. -/
theorem disc_map_constant_of_translation_orbit
    (H : ClosedSubgroup DiscAut) (Ω : Set ℂ)
    (hconj : ConformallyConjugateToTranslations H Ω)
    (b : unitDisc) (f : unitDisc → unitDisc)
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (himage : ∀ x, ∃ γ : H, γ.val.val b = f x) :
    ∃ c : unitDisc, ∀ x, f x = c := by
  obtain ⟨φ, hφ, hinj, _, htrans, hfull⟩ :=
    exists_full_holomorphic_translation_coordinate H Ω hconj
  have him : ∀ x, (φ (f x)).im = (φ b).im := by
    intro x
    exact ((imaginary_eq_iff_translation_orbit H φ hinj htrans hfull b (f x)).mpr
      (himage x)).symm
  obtain ⟨c, hc⟩ := disc_holomorphic_constant_of_im_constant
    (φ ∘ f) (hφ.comp hf) (φ b).im him
  exact ⟨f discZero, fun x => hinj ((hc x).trans (hc discZero).symm)⟩

/-- A nonconstant preferred limit map and a translation-model limit group
exclude global contraction. The conjugacy premise is explicit and remains
an obligation of the nondiscrete-group classification. -/
theorem PreferredDiscLift.not_globallyContracting_of_translation_limit
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (G : unitDisc → unitDisc) (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G)
    (hn : ¬ ∃ c : unitDisc, ∀ x, G x = c)
    (hG : TendstoLocallyUniformly (fun n => liftedDiscIterate L.map 0 n) G atTop)
    (H : ClosedSubgroup DiscAut) (Ω : Set ℂ)
    (hconj : ConformallyConjugateToTranslations H Ω)
    (hgroups : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (L.cover n) : Set DiscAut)) H) :
    ¬ F.GloballyContracting := by
  intro hF
  exact hn (disc_map_constant_of_translation_orbit H Ω hconj discZero G hhol
    (L.limit_range_in_zero_orbit_of_global G hG H hgroups hF))

end MCWDClassification
