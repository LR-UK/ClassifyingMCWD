module
public import MCWDClassification.PreferredLimitDeckHomomorphisms
public import MCWDClassification.LimitDeckCompatibility
public import MCWDClassification.LimitGroupClosure

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- The convergent limit homomorphisms with their common closed target,
constructed as the closure of the increasing union of their images. -/
theorem exists_closed_limit_deck_homs
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (hs : Summable (fun i => 1 - F.distortion i z))
    (ψ : ∀ n, discDeckGroup (L.cover n) →* discDeckGroup (L.cover (n + 1)))
    (hψ : ∀ n γ x, (ψ n γ).val.val (L.map n x) = L.map n (γ.val.val x))
    (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ k, TendstoLocallyUniformly (fun n => liftedDiscIterate L.map k n) (G k) atTop) :
    ∃ (Γ : ClosedSubgroup DiscAut) (Ψ : ∀ k, discDeckGroup (L.cover k) →* Γ),
      (∀ k γ, Tendsto (fun n => (deckHomIterate F L.cover ψ k n γ).val)
        atTop (𝓝 (Ψ k γ).val)) ∧
      (∀ k γ x, (Ψ k γ).val.val (G k x) = G k (γ.val.val x)) ∧
      (∀ k γ, (Ψ k γ).val = (Ψ (k + 1) (ψ k γ)).val) ∧
      (Γ : Set DiscAut) = closure (⋃ k, Set.range (fun γ => (Ψ k γ).val)) := by
  obtain ⟨P, hP, hinter⟩ := L.exists_limit_deck_homs hs ψ hψ G hG
  have hc := L.limit_deck_homs_compatible ψ hψ P hP
  have hm := L.limit_deck_ranges_monotone ψ P hc
  let Γ := closedSubgroupOfRanges (fun k => (P k).range)
  have hmem (k : ℕ) (γ : discDeckGroup (L.cover k)) : P k γ ∈ Γ :=
    mem_closedSubgroupOfRanges (fun k => (P k).range) k ⟨γ, rfl⟩
  let Ψ : ∀ k, discDeckGroup (L.cover k) →* Γ := fun k => (P k).codRestrict Γ (hmem k)
  refine ⟨Γ, Ψ, hP, hinter, hc, ?_⟩
  exact closedSubgroupOfRanges_carrier (fun k => (P k).range) hm

end MCWDClassification.PreferredDiscLift
