module
public import MCWDClassification.GrandOrbitFiniteInvariance

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/--Source: source/MCWD.pdf.                  
                                                                       -/
theorem grandOrbit_closure_eq_limit_orbit_preimage
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hn : ¬ ∃ c : unitDisc, ∀ x, G 0 x = c)
    (hlim : TendstoLocallyUniformly G id atTop)
    (hfac : ∀ n u, G n u = G (n + 1) (L.map n u))
    (ψ : ∀ n, discDeckGroup (L.cover n) →* discDeckGroup (L.cover (n + 1)))
    (H : ClosedSubgroup DiscAut) (Ψ : ∀ n, discDeckGroup (L.cover n) →* H)
    (hc : ∀ n γ, (Ψ n γ).val = (Ψ (n + 1) (ψ n γ)).val)
    (hΨ : ∀ n γ u, G n (γ.val.val u) = (Ψ n γ).val.val (G n u))
    (ht : ∀ n γ, Tendsto (fun m => (deckHomIterate F L.cover ψ n m γ).val)
      atTop (𝓝 (Ψ n γ).val))
    (hcl : closure (⋃ k, Set.range (fun γ => (Ψ k γ).val)) = (H : Set DiscAut))
    (a : unitDisc) :
    closure (F.grandOrbit ((L.cover 0).projection a)) =
      (L.cover 0).projection '' ((G 0) ⁻¹' {b | ∃ e : H, e.val.val (G 0 a) = b}) := by
  have hset : (fun e : DiscAut => e.val (G 0 a)) ''
      (⋃ k, Set.range (fun γ => (Ψ k γ).val)) =
      {v | ∃ k : ℕ, ∃ γ : discDeckGroup (L.cover k), (Ψ k γ).val.val (G 0 a) = v} := by
    ext v
    constructor
    · rintro ⟨e, he, hev⟩
      obtain ⟨k, γ, rfl⟩ := mem_iUnion.mp he
      exact ⟨k, γ, hev⟩
    · rintro ⟨k, γ, hγ⟩
      exact ⟨(Ψ k γ).val, mem_iUnion.mpr ⟨k, ⟨γ, rfl⟩⟩, hγ⟩
  rw [L.grandOrbit_eq_finite_limit_orbit_preimage G hG hlim hfac ψ H Ψ hc hΨ ht a]
  have hi := L.finite_limit_orbit_deckInvariant G ψ H Ψ hc hΨ a
  rw [← hset] at hi ⊢
  exact closure_projected_limit_orbit (L.cover 0) (G 0) (hG 0).continuous
    (disc_nonconstant_isOpenMap (G 0) (hG 0) hn) _ H hcl a hi

end MCWDClassification.PreferredDiscLift
