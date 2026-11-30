module
public import MCWDClassification.PreferredLimitEventualIsometry
public import MCWDClassification.DiscAutomorphismGroup

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
namespace MCWDClassification

/-- Equivariance of the identity map makes the source automorphism group
a subgroup of the target, with the given homomorphism equal to inclusion. -/
theorem discSubgroup_le_of_identity_equivariance
    (A B : Subgroup DiscAut) (Ψ : A →* B)
    (h : ∀ γ : A, ∀ a : unitDisc, γ.val.val a = (Ψ γ).val.val a) : A ≤ B := by
  intro γ hγ
  let e : A := ⟨γ, hγ⟩
  have he : γ = (Ψ e).val := by
    apply Subtype.ext
    apply Homeomorph.ext
    exact h e
  rw [he]
  exact (Ψ e).property

/-- In the eventually-isometric case, the finite-time deck groups are
subgroups of the limit group for all sufficiently large times. This is
derived from identity limit maps and equivariance, not assumed. -/
theorem PreferredDiscLift.eventually_deckGroup_le_of_eventuallyIsometric
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (G : ℕ → unitDisc → unitDisc)
    (hlim : ∀ k, TendstoLocallyUniformly (fun n => liftedDiscIterate P.map k n) (G k) atTop)
    (hcompat : ∀ k, G k = G (k + 1) ∘ P.map k)
    (H : ClosedSubgroup DiscAut) (Ψ : ∀ n, discDeckGroup (P.cover n) →* H)
    (hequiv : ∀ n γ a, G n (γ.val.val a) = (Ψ n γ).val.val (G n a))
    (hF : F.InfinitesimallyEventuallyIsometric) :
    ∀ᶠ n in atTop, discDeckGroup (P.cover n) ≤ H.toSubgroup := by
  have hid := (P.infinitesimallyEventuallyIsometric_iff_eventually_limit_id G hlim hcompat).mp hF
  filter_upwards [hid] with n hn
  apply discSubgroup_le_of_identity_equivariance _ _ (Ψ n)
  intro γ a
  simpa only [hn, id_eq] using hequiv n γ a

end MCWDClassification
