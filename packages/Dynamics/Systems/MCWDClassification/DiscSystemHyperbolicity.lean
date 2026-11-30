module
public import MCWDClassification.Systems
public import MCWDClassification.DiscRotations

@[expose] public section
open Set Function Topology
open scoped Manifold ContDiff
noncomputable section
namespace MCWDClassification
open RiemannDynamics AreaDeficit.Surfaces

/-- On a simply connected surface, the universal path-cover projection is
 an analytic diffeomorphism. Its analytic inverse is checked in the existing
 path-cover charts, without changing the inherited manifold structures. -/
theorem exists_pathCover_projection_diffeomorph {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [SimplyConnectedSpace X] (x₀ : X) :
    ∃ E : PathCover x₀ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ X,
      ∀ u, E u = pathCoverProj x₀ u := by
  have hb : Bijective (pathCoverProj x₀) := by
    constructor
    · rintro ⟨x, c⟩ ⟨y, d⟩ h
      change x = y at h
      subst y
      have hcd : c = d := Subsingleton.elim _ _
      subst d
      rfl
    · intro x
      exact ⟨⟨x, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x)⟩, rfl⟩
  let E : PathCover x₀ ≃ₜ X :=
    (Equiv.ofBijective (pathCoverProj x₀) hb).toHomeomorphOfContinuousOpen
      (contMDiff_pathCoverProj x₀).continuous (pathCoverProj_isCoveringMap x₀).isOpenMap
  have hp (x : X) : pathCoverProj x₀ (E.symm x) = x := E.apply_symm_apply x
  have hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω E.symm := by
    intro x
    obtain ⟨e, he, f, hf, hpc, hx, hmap, hcomm⟩ :=
      exists_charts_pathCoverProj_comm x₀ (E.symm x)
    rw [hp] at hx
    have htarget : f x ∈ e.target := by
      rw [← hp x, hcomm (E.symm x) hpc]
      exact e.map_source hpc
    have hs : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun y => e.symm (f y)) x :=
      (contMDiffAt_symm_of_mem_maximalAtlas he htarget).comp x
        (contMDiffAt_of_mem_maximalAtlas hf hx)
    apply hs.congr_of_eventuallyEq
    apply Filter.eventuallyEq_of_mem ((e.open_source.preimage E.symm.continuous).mem_nhds hpc)
    intro y hy
    have hycomm : f y = e (E.symm y) := by
      simpa only [hp] using hcomm (E.symm y) hy
    change E.symm y = e.symm (f y)
    rw [hycomm]
    exact (e.left_inv hy).symm
  refine ⟨{ toEquiv := E.toEquiv, contMDiff_toFun := contMDiff_pathCoverProj x₀, contMDiff_invFun := hi }, fun _ => rfl⟩

/-- The disc is hyperbolic in the reused universal-path-cover definition. -/
theorem unitDisc_isHyperbolic : RiemannDynamics.IsHyperbolic unitDisc := by
  let : SimplyConnectedSpace unitDisc := unitDisc_simplyConnected
  intro x₀
  obtain ⟨E, _⟩ := exists_pathCover_projection_diffeomorph x₀
  exact ⟨E⟩

end MCWDClassification
