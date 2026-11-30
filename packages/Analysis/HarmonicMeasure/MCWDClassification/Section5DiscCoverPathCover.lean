module
public import MCWDClassification.PreferredLiftComparison
public import RiemannDynamics.Uniformization.HyperbolicSurface
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Complex RiemannDynamics AreaDeficit.Surfaces
open scoped Topology Manifold ContDiff
noncomputable section
namespace MCWDClassification

/-- Holomorphic disc maps are analytic for the actual inherited open-manifold
structures. This upgrades existing holomorphic cover changes without choosing
replacement charted-space instances. -/
theorem contMDiff_disc_map_of_mdifferentiable {f : unitDisc → unitDisc}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f := by
  let g : ℂ → ℂ := planeExtension (fun z => (f z : ℂ))
  have hg : AnalyticOnNhd ℂ g (ball 0 1) :=
    (planeExtension_differentiableOn ((mdifferentiable_subtype_val unitDisc).comp hf)).analyticOnNhd
      isOpen_ball
  have heq : (fun z : unitDisc => g z) = (fun z : unitDisc => (f z : ℂ)) := by
    funext z
    exact planeExtension_coe _ z
  intro z
  have hv : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (Subtype.val ∘ f) z := by
    rw [show (Subtype.val ∘ f) = (fun z : unitDisc => g z) from heq.symm]
    exact ((hg z z.property).contDiffAt.contMDiffAt).comp z (contMDiff_subtype_val z)
  exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff f univ z).mp hv

/-- A holomorphic disc-cover change is an analytic diffeomorphism for the
existing disc manifold. -/
theorem DiscAut.exists_analytic_diffeomorph (e : DiscAut) :
    ∃ E : unitDisc ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ unitDisc, ∀ z, E z = e.val z := by
  exact ⟨{ toEquiv := e.val.toEquiv
           contMDiff_toFun := contMDiff_disc_map_of_mdifferentiable e.property.1
           contMDiff_invFun := contMDiff_disc_map_of_mdifferentiable e.property.2 }, fun _ => rfl⟩

/-- Every actual universal disc covering is the path-cover projection in
analytic disc coordinates. The commutation identity, rather than an assumed
Green or radial-limit property, is the output. -/
theorem DiscCover.exists_pathCover_diffeomorph
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [T2Space M] [ConnectedSpace M] [IsManifold 𝓘(ℂ) ω M] [NoncompactSpace M]
    (p : DiscCover M) {q : M} (hG : HasGreenFunction q) :
    ∃ E : PathCover (p.projection discZero) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ unitDisc,
      ∀ pc, p.projection (E pc) = pathCoverProj (p.projection discZero) pc := by
  let x₀ := p.projection discZero
  obtain ⟨E₀⟩ := (isHyperbolic_of_hasGreenFunction hG) x₀
  let P : DiscCover M :=
    { projection := pathCoverProj x₀ ∘ E₀.symm
      holomorphic := ((contMDiff_pathCoverProj x₀).mdifferentiable (by simp)).comp
        (E₀.symm.mdifferentiable (by simp))
      covering := (pathCoverProj_isCoveringMap x₀).comp_homeomorph E₀.symm.toHomeomorph
      surjective := by
        let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace ℂ M
        let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
        intro y
        let pc : PathCover x₀ := ⟨y, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ y)⟩
        refine ⟨E₀ pc, ?_⟩
        change pathCoverProj x₀ (E₀.symm (E₀ pc)) = y
        rw [E₀.symm_apply_apply]
        rfl }
  have hb : p.projection discZero = P.projection (E₀ (pathCoverBase x₀)) := by
    change x₀ = pathCoverProj x₀ (E₀.symm (E₀ (pathCoverBase x₀)))
    rw [E₀.symm_apply_apply]
    rfl
  obtain ⟨e, _, he⟩ := exists_pointed_disc_cover_change p P discZero
    (E₀ (pathCoverBase x₀)) hb
  obtain ⟨D, hD⟩ := e.exists_analytic_diffeomorph
  refine ⟨E₀.trans D.symm, ?_⟩
  intro pc
  have h := congrFun he (D.symm (E₀ pc))
  change P.projection (e.val (D.symm (E₀ pc))) = p.projection (D.symm (E₀ pc)) at h
  rw [← hD, D.apply_symm_apply] at h
  exact h.symm.trans (by change pathCoverProj x₀ (E₀.symm (E₀ pc)) = _; rw [E₀.symm_apply_apply])

end MCWDClassification
