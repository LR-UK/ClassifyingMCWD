module
public import MCWDClassification.Section5BoundedFatou
public import MCWDClassification.Section5ProperLiftRadialNorm

@[expose] public section
open Set Filter Topology Metric Function MeasureTheory Complex AreaDeficit.Surfaces
open scoped Real Manifold
noncomputable section
namespace MCWDClassification

/-- The radius parametrisation used by the end theory approaches one from
below as an ordinary real variable. -/
theorem tendsto_radius_coe_nhdsLT_one :
    Tendsto (Subtype.val : Ico (0 : ℝ) 1 → ℝ) radialApproach (𝓝[<] 1) := by
  rw [nhdsWithin]
  exact tendsto_inf.mpr ⟨tendsto_comap,
    tendsto_principal.mpr (Eventually.of_forall (fun r => r.property.2))⟩

/-- Every holomorphic disc self-map has complex radial limits at almost
every real angle, in the exact radius filter used for surface ends. -/
theorem holomorphic_disc_radial_limits_ae
    (g : unitDisc → unitDisc) (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) :
    ∀ᵐ θ : ℝ, ∃ w : ℂ,
      Tendsto (fun r => (g (discRadiusPoint (circleMap 0 1 θ) (by simp) r) : ℂ))
        radialApproach (𝓝 w) := by
  let G := planeExtension (fun z => (g z : ℂ))
  have hG : DifferentiableOn ℂ G (ball 0 1) :=
    planeExtension_differentiableOn ((mdifferentiable_subtype_val unitDisc).comp hg)
  have hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖G z‖ ≤ 1 := by
    intro z hz
    rw [show G z = (g ⟨z, hz⟩ : ℂ) from planeExtension_coe _ ⟨z, hz⟩]
    exact (mem_ball_zero_iff.mp (g ⟨z, hz⟩).property).le
  filter_upwards [bounded_holomorphic_radial_limits_ae G hG 1 zero_le_one hbound] with θ hθ
  obtain ⟨w, hw⟩ := hθ
  refine ⟨w, ?_⟩
  have hlim := hw.comp tendsto_radius_coe_nhdsLT_one
  have heq : (fun r : Ico (0 : ℝ) 1 => G ((r : ℂ) * circleMap 0 1 θ)) =
      (fun r => (g (discRadiusPoint (circleMap 0 1 θ) (by simp) r) : ℂ)) := by
    funext r
    exact planeExtension_coe _ (discRadiusPoint (circleMap 0 1 θ) (by simp) r)
  simpa only [Function.comp_def, heq] using hlim

/-- The first inner-function step of the author proof of5.5, now with
Fatou existence proved. Its sole remaining boundary input is5.4's a.e.
source-end convergence. No radial-limit existence is assumed. -/
theorem PreferredDiscLift.ae_unimodular_radial_limits_of_proper_map_and_ends
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (n : ℕ) (hp : IsProperMap (F.map n))
    (hends : ∀ᵐ θ : ℝ, ∃ e : SurfaceEnd (F.U n),
      SurfaceEnd.TendsToEndAlong
        (fun r => (P.cover n).projection
          (discRadiusPoint (circleMap 0 1 θ) (by simp) r)) radialApproach e) :
    ∀ᵐ θ : ℝ, ∃ w : ℂ, ‖w‖ = 1 ∧
      Tendsto (fun r => (P.map n
        (discRadiusPoint (circleMap 0 1 θ) (by simp) r) : ℂ)) radialApproach (𝓝 w) := by
  filter_upwards [hends, holomorphic_disc_radial_limits_ae (P.map n) (P.holomorphic n)]
    with θ hθ hlim
  obtain ⟨e, he⟩ := hθ
  obtain ⟨w, hw⟩ := hlim
  let ζ : Circle := ⟨circleMap 0 1 θ, by simp [Submonoid.unitSphere]⟩
  refine ⟨w, ?_, hw⟩
  exact P.radial_limit_norm_eq_one_of_proper_map_and_end n hp ζ e he w hw

end MCWDClassification