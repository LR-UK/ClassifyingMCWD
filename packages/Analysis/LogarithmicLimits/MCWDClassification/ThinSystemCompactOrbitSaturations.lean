module
public import MCWDClassification.ThinSystemCompactSaturations
public import MCWDClassification.OrbitLeafIntervals
public import MCWDClassification.CompactOrbitDiscBounds

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- Compactness of the leaf union over actual compact forward images.
Intersecting the fixed compact lifting region with each inverse image gives
a compact set of lifts; the uniform subunion theorem allows this set to vary
with time. -/
theorem exists_eventually_compact_orbit_saturations
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    ∃ (G : ℕ → unitDisc → unitDisc) (H : ClosedSubgroup DiscAut)
      (c : C(unitDisc, ℂ)) (D : ∀ n, SingularAnalyticFoliation (F.U n))
      (u : ∀ n, C(F.U n, ℝ)),
      (∀ n, TendstoLocallyUniformly (fun k => liftedDiscIterate P.map n k) (G n) atTop) ∧
      EventuallyGeometricallyConverges
        (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (H : Set DiscAut) ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c ∧ Injective c ∧
      (∀ γ : H, ∃ t : ℝ, ∀ a, c (γ.val.val a) = c a + (t : ℂ)) ∧
      (∀ t : ℝ, ∃ γ : H, ∀ a, c (γ.val.val a) = c a + (t : ℂ)) ∧
      (∀ n a, (D n).leaf ((P.cover n).projection a) =
        (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a) ∧
      (∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (c ∘ G n)) ∧
      (∀ n, ¬ ∃ v : ℂ, ∀ a, c (G n a) = v) ∧
      (∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im) ∧
      ∀ (K : Set (F.U 0)), IsCompact K → ∀ᶠ n in atTop,
        IsCompact ((D n).saturation ((fun x => F.orbit x n) '' K)) := by
  obtain ⟨G, H, c, D, u, hG, hg, hc, hi, ht, hf, hD, hhol, hnon, hu, hcompact⟩ :=
    P.exists_eventually_compact_descended_saturations hF hthin
  refine ⟨G, H, c, D, u, hG, hg, hc, hi, ht, hf, hD, hhol, hnon, hu, ?_⟩
  intro K hK
  obtain ⟨B, hBpos, hcover⟩ := P.exists_uniform_disc_cover_of_compact_orbits K hK
  let L : Set unitDisc := {a | RiemannDynamics.hyperbolicDistDisk 0 (a : ℂ) ≤ B}
  have hL : IsCompact L := disc_sublevel_isCompact discZero B
  obtain ⟨s, hs, hLs⟩ := compact_disc_norm_bound L hL
  let r := (max 0 s + 1) / 2
  let R := (r + 1) / 2
  have hm : max 0 s < 1 := max_lt zero_lt_one hs
  have hr : 0 ≤ r := by dsimp [r]; linarith [le_max_left (0 : ℝ) s]
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [R]; linarith
  have hR : R < 1 := by dsimp [R]; linarith
  have hLr : ∀ a ∈ L, (a : ℂ) ∈ ball (0 : ℂ) r := by
    intro a ha
    apply mem_ball_zero_iff.mpr
    have hb := hLs a ha
    dsimp [r]
    linarith [le_max_right (0 : ℝ) s]
  filter_upwards [hcompact L hL r R hr hrR hR hLr] with n hn
  let S : Set unitDisc := L ∩ (P.cover n).projection ⁻¹' ((fun x => F.orbit x n) '' K)
  have himage : IsCompact ((fun x => F.orbit x n) '' K) :=
    hK.image (F.continuous_orbit n)
  have hS : IsCompact S := hL.inter_right
    (himage.isClosed.preimage (P.cover n).holomorphic.continuous)
  have heq : (P.cover n).projection '' S = (fun x => F.orbit x n) '' K := by
    ext w
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha.2
    · intro hw
      obtain ⟨a, ha, hax⟩ := hcover n hw
      refine ⟨a, ⟨?_, ?_⟩, hax⟩
      · change RiemannDynamics.hyperbolicDistDisk 0 (a : ℂ) ≤ B
        change RiemannDynamics.hyperbolicDistDisk 0 (a : ℂ) < B at ha
        exact ha.le
      · change (P.cover n).projection a ∈ (fun x => F.orbit x n) '' K
        rw [hax]
        exact hw
  have hcpt := hn S hS (inter_subset_left : S ⊆ L)
  rw [heq] at hcpt
  exact hcpt

end MCWDClassification.PreferredDiscLift


