module
public import RiemannDynamics.Uniformization.HyperbolicSurface
public import RiemannDynamics.Uniformization.Trichotomy
public import RiemannDynamics.Uniformization.PuncturedPlaneBridge

@[expose] public section
open Set Function Metric Filter Topology TopologicalSpace
open scoped Manifold ContDiff
noncomputable section
namespace MCWDClassification

/-- The two-omitted-values uniformisation argument, returning the existing
intrinsic hyperbolicity predicate. The plane/sphere exclusions reuse the proof
of RiemannDynamics.exists_disc_covering_of_models (Rempe, Apache 2.0). -/
theorem isHyperbolic_planeDomain_of_two_omitted (U : Opens ℂ) [ConnectedSpace U]
    {a b : ℂ} (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U) :
    RiemannDynamics.IsHyperbolic U := by
  intro x₀
  let : LocallyPathConnectedSpace U := ChartedSpace.locallyPathConnectedSpace ℂ U
  let : PathConnectedSpace U := PathConnectedSpace.of_locallyPathConnectedSpace
  have : T2Space (RiemannDynamics.PathCover x₀) := RiemannDynamics.t2space_pathCover x₀
  have : SimplyConnectedSpace (RiemannDynamics.PathCover x₀) := RiemannDynamics.simplyConnectedSpace_pathCover x₀
  have : SecondCountableTopology (RiemannDynamics.PathCover x₀) := RiemannDynamics.secondCountableTopology_pathCover x₀
  have hinf : (U : Set ℂ).Infinite := infinite_of_mem_nhds (x₀ : ℂ) (U.isOpen.mem_nhds x₀.property)
  have hproj := RiemannDynamics.contMDiff_pathCoverProj x₀
  have hsurj : Surjective (RiemannDynamics.pathCoverProj x₀) := fun y =>
    ⟨⟨y, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ y)⟩, rfl⟩
  rcases RiemannDynamics.uniformization_trichotomy (RiemannDynamics.PathCover x₀) with h | h | h
  · exact h
  · obtain ⟨E⟩ := h
    let F : ℂ → ℂ := fun z => ((RiemannDynamics.pathCoverProj x₀ (E.symm z) : U) : ℂ)
    have hF : Differentiable ℂ F :=
      (contMDiff_subtype_val.comp (hproj.comp E.symm.contMDiff)).contDiff.differentiable (by simp)
    obtain ⟨c, hc⟩ := FunctionTheory.exists_eq_const_of_two_omitted_values hF hab
      (fun z he => ha (he ▸ (RiemannDynamics.pathCoverProj x₀ (E.symm z)).property))
      (fun z he => hb (he ▸ (RiemannDynamics.pathCoverProj x₀ (E.symm z)).property))
    have hsub : (U : Set ℂ) ⊆ {c} := by
      intro z hz
      obtain ⟨w, hw⟩ := (hsurj.comp E.symm.surjective) ⟨z, hz⟩
      have he : F w = z := congrArg Subtype.val hw
      rw [hc] at he
      exact he.symm
    exact (hinf ((Set.finite_singleton c).subset hsub)).elim
  · obtain ⟨E⟩ := h
    let : CompactSpace (RiemannDynamics.PathCover x₀) := E.toHomeomorph.symm.compactSpace
    let : CompactSpace U := hsurj.compactSpace hproj.continuous
    have hc : IsCompact (U : Set ℂ) := isCompact_iff_compactSpace.mpr inferInstance
    have he : (U : Set ℂ) = univ :=
      (show IsClopen (U : Set ℂ) from ⟨hc.isClosed, U.isOpen⟩).eq_univ ⟨x₀, x₀.property⟩
    exfalso
    apply ha
    change a ∈ (U : Set ℂ)
    rw [he]
    trivial

end MCWDClassification
