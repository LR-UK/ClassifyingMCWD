module
public import MCWDClassification.ImaginaryCoordinateNonconstant
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section
open Set Function Filter Topology Metric AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- A nonconstant holomorphic disc function is nonconstant on every
nonempty open subset. This prevents degenerate local foliation models. -/
theorem disc_holomorphic_nonconstant_on_open
    (h : unitDisc → ℂ) (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (hn : ¬ ∃ c : ℂ, ∀ x, h x = c)
    (S : Set unitDisc) (hS : IsOpen S) (hSne : S.Nonempty) :
    ¬ ∃ c : ℂ, ∀ x ∈ S, h x = c := by
  rintro ⟨c, hc⟩
  obtain ⟨a, ha⟩ := hSne
  have hT : IsOpen ((Subtype.val : unitDisc → ℂ) '' S) :=
    unitDisc.isOpen.isOpenMap_subtype_val S hS
  have heq : planeExtension h =ᶠ[𝓝 (a : ℂ)] (fun _ => c) := by
    filter_upwards [hT.mem_nhds (mem_image_of_mem Subtype.val ha)] with z hz
    obtain ⟨b, hb, rfl⟩ := hz
    simpa only [planeExtension_coe] using hc b hb
  have han : AnalyticOnNhd ℂ (planeExtension h) (ball (0 : ℂ) 1) :=
    (planeExtension_differentiableOn hh).analyticOnNhd isOpen_ball
  have hall := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball (0 : ℂ) 1).isPreconnected a.property heq
  exact hn ⟨c, fun x => by simpa only [planeExtension_coe] using hall x.property⟩

/-- The imaginary-coordinate descent admits a nonconstant holomorphic
potential on a neighbourhood of every surface point. These are the actual
horizontal-line local models required in the manuscript at line 249. -/
theorem exists_local_holomorphic_level_model
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (h : unitDisc → ℂ)
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (hn : ¬ ∃ c : ℂ, ∀ x, h x = c)
    (u : M → ℝ) (hu : ∀ x, u (p.projection x) = (h x).im) (y : M) :
    ∃ (V : Set M) (q : M → ℂ), IsOpen V ∧ y ∈ V ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q V ∧
      (¬ ∃ c : ℂ, ∀ w ∈ V, q w = c) ∧
      ∀ w ∈ V, u w = (q w).im := by
  obtain ⟨a, rfl⟩ := p.surjective y
  obtain ⟨e, ha, hep⟩ := p.covering.isLocalHomeomorph a
  have he : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source := by
    rw [← hep]
    exact p.holomorphic.mdifferentiableOn
  have hei := AreaDeficit.Surfaces.mdifferentiableOn_symm he
  have hloc : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (h ∘ e.symm) e.target := by
    intro w hw
    exact ((hh (e.symm w)).comp w
      ((hei w hw).mdifferentiableAt (e.open_target.mem_nhds hw))).mdifferentiableWithinAt
  refine ⟨e.target, h ∘ e.symm, e.open_target, ?_, hloc, ?_, ?_⟩
  · simpa only [hep] using e.map_source ha
  · rintro ⟨c, hc⟩
    apply disc_holomorphic_nonconstant_on_open h hh hn e.source e.open_source ⟨a, ha⟩
    refine ⟨c, ?_⟩
    intro x hx
    simpa only [comp_apply, e.left_inv hx] using hc (e x) (e.map_source hx)
  · intro w hw
    have hpw : p.projection (e.symm w) = w := by
      rw [hep]
      exact e.right_inv hw
    simpa only [hpw, comp_apply] using hu (e.symm w)

/-- The translation-coordinate construction supplies local holomorphic
level models for the same descended harmonic function. Nonconstancy comes
from the nonconstant limit map and injective translation coordinate. -/
theorem exists_harmonic_translation_coordinate_with_local_models
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (H : ClosedSubgroup DiscAut)
    (φ : C(unitDisc, ℂ)) (G : C(unitDisc, unitDisc))
    (hφhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) (hφinj : Injective φ)
    (hGhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G)
    (hGn : ¬ ∃ a : unitDisc, ∀ x, G x = a)
    (Ψ : discDeckGroup p →* H)
    (hG : ∀ γ x, G (γ.val.val x) = (Ψ γ).val.val (G x))
    (hφ : ∀ γ : H, ∃ t : ℝ, ∀ x, φ (γ.val.val x) = φ x + (t : ℂ)) :
    ∃ u : C(M, ℝ), (∀ x, u (p.projection x) = (φ (G x)).im) ∧
      RiemannDynamics.MHarmonicOn u univ ∧
      ∀ y : M, ∃ (V : Set M) (q : M → ℂ), IsOpen V ∧ y ∈ V ∧
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q V ∧
        (¬ ∃ c : ℂ, ∀ w ∈ V, q w = c) ∧
        ∀ w ∈ V, u w = (q w).im := by
  obtain ⟨u, hu, hh⟩ := exists_harmonic_translation_coordinate p H φ G hφhol hGhol Ψ hG hφ
  refine ⟨u, hu, hh, ?_⟩
  intro y
  exact exists_local_holomorphic_level_model p (φ ∘ G) (hφhol.comp hGhol)
    (coordinate_comp_nonconstant φ hφinj G hGn) u hu y

end MCWDClassification
