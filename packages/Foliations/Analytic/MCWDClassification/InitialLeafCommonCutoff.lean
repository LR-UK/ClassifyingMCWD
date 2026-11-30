module
public import MCWDClassification.InitialLeafCutoffNoncoincidence
public import MCWDClassification.PreferredOrbitDistanceLimits
public import MCWDClassification.IdentityTailDeckInclusion

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
namespace MCWDClassification

/-- The cutoff in the author's revised Definition 1.7 is common to all
initial transverse leaves. It comes from stabilization of lifted orbits
and inclusion of the late deck groups in the translation model group. -/
theorem PreferredDiscLift.exists_initial_leaf_noncoincidence_cutoff
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (G : ℕ → unitDisc → unitDisc)
    (hlim : ∀ k, TendstoLocallyUniformly (fun n => liftedDiscIterate P.map k n) (G k) atTop)
    (hcompat : ∀ k, G k = G (k + 1) ∘ P.map k)
    (H : ClosedSubgroup DiscAut) (Ψ : ∀ n, discDeckGroup (P.cover n) →* H)
    (hequiv : ∀ n γ a, G n (γ.val.val a) = (Ψ n γ).val.val (G n a))
    (φ : unitDisc → ℂ) (hi : Injective φ)
    (htrans : ∀ γ : H, ∃ t : ℝ, ∀ v, φ (γ.val.val v) = φ v + (t : ℂ))
    (C : SingularAnalyticFoliation (F.U 0))
    (hleaf : ∀ a, C.leaf ((P.cover 0).projection a) =
      (P.cover 0).projection '' levelComponent (fun v => (φ (G 0 v)).re) a)
    (hF : F.InfinitesimallyEventuallyIsometric) :
    ∃ N : ℕ, ∀ a x, x ∈ C.leaf a → ∀ y, y ∈ C.leaf a →
      F.orbit x N ≠ F.orbit y N → ¬ F.EventuallyCoincident x y := by
  have hstab := P.eventually_liftedIterate_eq_limit_of_eventuallyIsometric G hlim hcompat hF
  have hsub := P.eventually_deckGroup_le_of_eventuallyIsometric G hlim hcompat H Ψ hequiv hF
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hstab.and hsub)
  refine ⟨N, P.initial_leaf_noncoincidence_at_cutoff (G 0) φ hi (H : Set DiscAut)
    ?_ N ?_ ?_ C hleaf⟩
  · intro γ hγ
    exact htrans ⟨γ, hγ⟩
  · intro n hn γ
    exact (hN n hn).2 γ.property
  · intro n hn v
    rw [← (hN n hn).1 v]
    exact P.lifted_orbit_projects n v

end MCWDClassification
