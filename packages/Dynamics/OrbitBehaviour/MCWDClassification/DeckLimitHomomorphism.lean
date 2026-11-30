module
public import MCWDClassification.DeckLimitIntertwining

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Once the propagated deck maps converge, their limits form the
homomorphism Ψ_k in Lemma 4.3. No algebraic property of the limits is assumed. -/
def deckHomLimit {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (ψ : ∀ n, discDeckGroup (L.cover n) →* discDeckGroup (L.cover (n + 1)))
    (k : ℕ) (E : discDeckGroup (L.cover k) → DiscAut)
    (hE : ∀ γ, Tendsto (fun n => (deckHomIterate F L.cover ψ k n γ).val) atTop (𝓝 (E γ))) :
    discDeckGroup (L.cover k) →* DiscAut where
  toFun := E
  map_one' := by
    have ht := hE 1
    simp only [map_one, OneMemClass.coe_one] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  map_mul' := by
    intro γ δ
    have ht := hE (γ * δ)
    have hp := (hE γ).mul (hE δ)
    simp only [map_mul, Subgroup.coe_mul] at ht
    exact tendsto_nhds_unique ht hp

end MCWDClassification
