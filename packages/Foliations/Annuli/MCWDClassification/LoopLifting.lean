module
public import MCWDClassification.InjectivityRadius
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section
open Set Function
open scoped Manifold unitInterval
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

variable {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M]

omit [T1Space M] in
/-- A nontrivial based loop lifts from a chosen point to a different point
of the same covering fibre, as in the reverse inequality of Lemma 2.11. -/
theorem exists_nonclosed_loop_lift (p : DiscCover M) (a : unitDisc)
    (γ : Path (p.projection a) (p.projection a))
    (hγ : ¬ γ.Homotopic (Path.refl (p.projection a))) :
    ∃ b : unitDisc, p.projection b = p.projection a ∧ b ≠ a ∧
      ∃ Γ : Path a b, ∀ t : I, p.projection (Γ t) = γ t := by
  obtain ⟨G, hfac, hzero⟩ := p.covering.exists_path_lifts γ.toContinuousMap a γ.source
  have hone : p.projection (G 1) = p.projection a :=
    (congrFun hfac 1).trans γ.target
  have hne : G 1 ≠ a := by
    intro he
    let Γ : Path a a := ⟨G, hzero, he⟩
    let : SimplyConnectedSpace unitDisc := unitDisc_simplyConnected
    have hnull := (SimplyConnectedSpace.paths_homotopic Γ (Path.refl a)).map
      (⟨p.projection, p.continuous⟩ : C(unitDisc, M))
    have heq : Γ.map p.continuous = γ := by
      ext t
      exact congrFun hfac t
    apply hγ
    have hrefl : (Path.refl a).map p.continuous = Path.refl (p.projection a) := by
      ext t
      rfl
    simpa only [heq, hrefl] using hnull
  exact ⟨G 1, hone, hne, ⟨G, hzero, rfl⟩, fun t => congrFun hfac t⟩

end MCWDClassification

