module
public import MCWDClassification.ClosedLimitDeckHomomorphisms
public import MCWDClassification.NearIdentityDeckConvergence

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- Upper-limit clause of geometric convergence in Lemma 4.3: a limit of
actual deck maps belongs to the common closed group, by near-identity
intertwining of the limit maps G_k and the homomorphisms Ψ_k. -/
theorem limit_deck_upper_condition
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (G : ℕ → unitDisc → unitDisc) (hG : TendstoLocallyUniformly G id atTop)
    (Γ : ClosedSubgroup DiscAut) (Ψ : ∀ k, discDeckGroup (L.cover k) →* Γ)
    (hi : ∀ k γ x, (Ψ k γ).val.val (G k x) = G k (γ.val.val x))
    (s : ℕ → ℕ) (hs : StrictMono s) (x : ℕ → DiscAut) (A : DiscAut)
    (hx : ∀ n, x n ∈ discDeckGroup (L.cover (s n)))
    (ht : Tendsto x atTop (𝓝 A)) : A ∈ Γ := by
  let γ : ∀ n, discDeckGroup (L.cover (s n)) := fun n => ⟨x n, hx n⟩
  have hg : TendstoLocallyUniformly (fun n => G (s n)) id atTop := by
    intro u hu a
    obtain ⟨V, hV, hv⟩ := hG u hu a
    exact ⟨V, hV, hs.tendsto_atTop.eventually hv⟩
  have he : Tendsto (fun n => (Ψ (s n) (γ n)).val) atTop (𝓝 A) :=
    discAut_tendsto_of_nearIdentity_intertwining (fun n => G (s n)) hg x _ A ht
      (fun n a => hi (s n) (γ n) a)
  exact Γ.isClosed'.mem_of_tendsto he (Eventually.of_forall fun n => (Ψ (s n) (γ n)).property)

end MCWDClassification.PreferredDiscLift
