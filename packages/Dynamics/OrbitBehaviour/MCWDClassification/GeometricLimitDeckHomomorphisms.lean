module
public import MCWDClassification.LimitDeckUpperConvergence
public import MCWDClassification.LimitDeckLowerConvergence
public import MCWDClassification.EventualGeometricLimits

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/--Source: source/MCWD.pdf.                         
                                                                                -/
theorem exists_geometric_limit_deck_homs
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (hs : Summable (fun i => 1 - F.distortion i z))
    (ψ : ∀ n, discDeckGroup (L.cover n) →* discDeckGroup (L.cover (n + 1)))
    (hψ : ∀ n γ x, (ψ n γ).val.val (L.map n x) = L.map n (γ.val.val x))
    (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ k, TendstoLocallyUniformly (fun n => liftedDiscIterate L.map k n) (G k) atTop)
    (htail : TendstoLocallyUniformly G id atTop) :
    ∃ (Γ : ClosedSubgroup DiscAut) (Ψ : ∀ k, discDeckGroup (L.cover k) →* Γ),
      EventuallyGeometricallyConverges (fun n => (discDeckGroup (L.cover n) : Set DiscAut))
        (Γ : Set DiscAut) ∧
      (∀ k γ, Tendsto (fun n => (deckHomIterate F L.cover ψ k n γ).val)
        atTop (𝓝 (Ψ k γ).val)) ∧
      (∀ k γ x, (Ψ k γ).val.val (G k x) = G k (γ.val.val x)) ∧
      (∀ k γ, (Ψ k γ).val = (Ψ (k + 1) (ψ k γ)).val) ∧
      (Γ : Set DiscAut) = closure (⋃ k, Set.range (fun γ => (Ψ k γ).val)) := by
  obtain ⟨Γ, Ψ, he, hi, hc, hcl⟩ := L.exists_closed_limit_deck_homs hs ψ hψ G hG
  refine ⟨Γ, Ψ, ?_, he, hi, hc, hcl⟩
  exact ⟨L.limit_deck_upper_condition G htail Γ Ψ hi,
    L.limit_deck_lower_condition ψ Γ Ψ he hcl⟩

end MCWDClassification.PreferredDiscLift
