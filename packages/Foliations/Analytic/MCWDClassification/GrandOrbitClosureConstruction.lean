module
public import MCWDClassification.GrandOrbitClosureIdentity
public import MCWDClassification.LimitGroupGeometry

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- The limit maps, geometric limit group and grand-orbit closure formula
are constructed from the noncontracting system, without extra limit data. -/
theorem exists_grandOrbit_closure_model
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) :
    ∃ (G : ℕ → unitDisc → unitDisc) (Γ : ClosedSubgroup DiscAut),
      (∀ k, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G k) ∧ G k discZero = discZero ∧
        (¬ ∃ c : unitDisc, ∀ x, G k x = c) ∧
        TendstoLocallyUniformly (fun n => liftedDiscIterate L.map k n) (G k) atTop) ∧
      EventuallyGeometricallyConverges (fun n => (discDeckGroup (L.cover n) : Set DiscAut))
        (Γ : Set DiscAut) ∧
      (∀ a : unitDisc, closure (F.grandOrbit ((L.cover 0).projection a)) =
        (L.cover 0).projection '' ((G 0) ⁻¹' {v | ∃ γ : Γ, γ.val.val (G 0 a) = v})) ∧
      (DiscreteTopology Γ ↔ F.EssentiallyThick) := by
  have hs : Summable (fun i => 1 - F.distortion i z) := by
    by_contra hn
    exact hF ((F.infinitesimallyContracting_iff_at z).mpr
      ((not_summable_iff_tendsto_nat_atTop_of_nonneg
        (fun n => F.distortion_defect_nonneg n z)).mp hn))
  obtain ⟨G, hG, ht⟩ := L.exists_disc_limit_sequence_of_summable hs
  have hnc := L.limit_maps_nonconstant G (fun k => (hG k).1)
    (fun k => (hG k).2.1) (fun k => (hG k).2.2.2) ht
  obtain ⟨ψ, hψ⟩ := L.exists_deck_homs
  obtain ⟨Γ, Ψ, hg, he, hΨ, hc, hcl⟩ := L.exists_geometric_limit_deck_homs hs ψ hψ G
    (fun k => (hG k).2.2.1) ht
  refine ⟨G, Γ, ?_, hg, ?_, L.limit_discrete_iff_essentiallyThick hs Γ hg⟩
  · intro k
    exact ⟨(hG k).1, (hG k).2.1, hnc k, (hG k).2.2.1⟩
  · intro a
    exact L.grandOrbit_closure_eq_limit_orbit_preimage G (fun k => (hG k).1)
      (hnc 0) ht (fun k u => congrFun (hG k).2.2.2 u) ψ Γ Ψ hc
      (fun k γ u => (hΨ k γ u).symm) he hcl.symm a

end MCWDClassification.PreferredDiscLift
