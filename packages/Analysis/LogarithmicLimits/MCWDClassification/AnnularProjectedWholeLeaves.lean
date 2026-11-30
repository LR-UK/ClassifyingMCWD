module
public import MCWDClassification.ProjectedIntervalArcLeaf
public import MCWDClassification.AnnularJoinCoordinateRegion
public import MCWDClassification.AnnularDeckJoiningArcs

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
namespace MCWDClassification

/--Source: source/MCWD.pdf.                      
                                                                            
                                                                      
                                                                     -/
theorem eventually_projected_deck_arcs_eq_levelComponent
    {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)] [∀ n, T2Space (M n)]
    [∀ n, ChartedSpace ℂ (M n)] [∀ n, IsManifold 𝓘(ℂ) 1 (M n)]
    (p : ∀ n, DiscCover (M n))
    (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hlim : TendstoLocallyUniformly G id atTop)
    (H : ClosedSubgroup DiscAut) (φ : ℂ → ℂ)
    (hφ : ContinuousOn φ (ball (0 : ℂ) 1))
    (hφi : InjOn φ (ball (0 : ℂ) 1))
    (htrans : ∀ γ ∈ H, ∃ τ : ℝ, ∀ z : unitDisc,
      φ (γ.val z : ℂ) = φ (z : ℂ) + (τ : ℂ))
    (Ψ : ∀ n, discDeckGroup (p n) →* H)
    (hΨ : ∀ n γ z, G n (γ.val.val z) = (Ψ n γ).val.val (G n z))
    (e : ∀ n, discDeckGroup (p n))
    (he : Tendsto (fun n => (e n).val) atTop (𝓝 1))
    (u : ∀ n, M n → ℝ)
    (hu : ∀ n z, u n ((p n).projection z) = (φ (G n z : ℂ)).im)
    {r : ℝ} (hr : r < 1) :
    ∀ᶠ n in atTop, ∀ (z : unitDisc) (β : C(Icc (0 : ℝ) 1, unitDisc)),
      Injective β → β ⟨0, by simp⟩ = z →
      β ⟨1, by simp⟩ = (e n).val.val z →
      (∀ t, ‖(β t : ℂ)‖ ≤ r) →
      (∀ t, (φ (G n (β t) : ℂ)).im = (φ (G n z : ℂ)).im) →
      (p n).projection '' range β = levelComponent (u n) ((p n).projection z) := by
  let R := (r + 1) / 2
  have hrR : r < R := by dsimp [R]; linarith
  have hR : R < 1 := by dsimp [R]; linarith
  obtain ⟨hU, hregion⟩ := eventually_annular_join_coordinate_region
    G hG hlim (fun n => (e n).val) he φ hφi hrR hR
  filter_upwards [hregion] with n hn
  intro z β hi h0 h1 hb hlevel
  obtain ⟨τ, hτ⟩ := htrans (Ψ n (e n)).val (Ψ n (e n)).property
  have hq : Continuous (fun a : unitDisc => φ (G n a : ℂ)) :=
    hφ.comp_continuous (continuous_subtype_val.comp (hG n).continuous)
      (fun a => (G n a).property)
  have ht : ∀ a : unitDisc, φ (G n ((e n).val.val a) : ℂ) =
      φ (G n a : ℂ) + (τ : ℂ) := by
    intro a
    rw [hΨ n (e n) a]
    exact hτ (G n a)
  have heq := projected_interval_translation_arc_eq_levelComponent
    (p n).projection (p n).holomorphic.continuous
    (p n).covering.isLocalHomeomorph.isOpenMap
    (e n).val.val (e n).property (u n) (fun a => φ (G n a : ℂ)) (hu n)
    {a : unitDisc | ‖(a : ℂ)‖ < R} hU hq.continuousOn hn.1 β hi
    (fun t => (hn.2 (β t) (hb t)).1) (fun t => (hn.2 (β t) (hb t)).2)
    (by rw [h0, h1])
    (fun t => (hlevel t).trans (hlevel ⟨1, by simp⟩).symm) τ ht
  rw [h1, (e n).property z] at heq
  exact heq

end MCWDClassification
