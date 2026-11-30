module
public import MCWDClassification.GrandOrbitReverseRelation

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/--Source: source/MCWD.pdf.                      
                                                                       
                                                   -/
theorem grandOrbit_eq_finite_limit_orbit_preimage
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hlim : TendstoLocallyUniformly G id atTop)
    (hfac : ∀ n u, G n u = G (n + 1) (L.map n u))
    (ψ : ∀ n, discDeckGroup (L.cover n) →* discDeckGroup (L.cover (n + 1)))
    (H : ClosedSubgroup DiscAut) (Ψ : ∀ n, discDeckGroup (L.cover n) →* H)
    (hc : ∀ n γ, (Ψ n γ).val = (Ψ (n + 1) (ψ n γ)).val)
    (hΨ : ∀ n γ u, G n (γ.val.val u) = (Ψ n γ).val.val (G n u))
    (ht : ∀ n γ, Tendsto (fun m => (deckHomIterate F L.cover ψ n m γ).val)
      atTop (𝓝 (Ψ n γ).val)) (a : unitDisc) :
    F.grandOrbit ((L.cover 0).projection a) = (L.cover 0).projection ''
      ((G 0) ⁻¹' {v | ∃ k : ℕ, ∃ γ : discDeckGroup (L.cover k), (Ψ k γ).val.val (G 0 a) = v}) := by
  have hinv (k : ℕ) (γ : discDeckGroup (L.cover k)) (x y : unitDisc)
      (h : x = (Ψ k γ).val.val y) : (Ψ k γ⁻¹).val.val x = y := by
    have hi := congrArg (fun u => (Ψ k γ).val.val.symm u) h
    rw [map_inv]
    change (Ψ k γ).val.val.symm x = y
    simpa only [Homeomorph.symm_apply_apply] using hi
  ext w
  constructor
  · intro hw
    obtain ⟨b, rfl⟩ := (L.cover 0).surjective w
    obtain ⟨k, γ, hγ⟩ := L.grandOrbit_implies_limit_deck_relation G hfac H Ψ hΨ a b hw
    exact ⟨b, ⟨k, γ⁻¹, hinv k γ _ _ hγ⟩, rfl⟩
  · rintro ⟨b, ⟨k, γ, hγ⟩, rfl⟩
    apply L.limit_deck_relation_implies_grandOrbit G hG hlim hfac ψ
      (fun n => H.toSubgroup.subtype.comp (Ψ n)) hc hΨ ht a b k γ⁻¹
    exact (hinv k γ _ _ hγ.symm).symm

end MCWDClassification.PreferredDiscLift

