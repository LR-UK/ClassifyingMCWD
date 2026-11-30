module
public import MCWDClassification.ThinSystemJordanCoordinates
public import MCWDClassification.OrbitLeafIntervals
public import MCWDClassification.CompactOrbitDiscBounds

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- The Jordan-leaf construction uniformly over the forward images of
any compact subset of U_0, using the manuscript's fixed-disc orbit bound
(original lines 899 and 915--918). Annular-neighbourhood and modulus claims remain separate. -/
theorem exists_eventually_jordan_orbit_coordinates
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
      ∀ (K : Set (F.U 0)), IsCompact K → ∀ᶠ n in atTop, ∀ x ∈ K,
        (D n).leaf (F.orbit x n) = levelComponent (u n) (F.orbit x n) ∧
        TauCeti.IsJordanCurve ((D n).leaf (F.orbit x n)) ∧
        ∃ a : unitDisc, ∃ γ : discDeckGroup (P.cover n),
          ∃ β : C(Icc (0 : ℝ) 1, unitDisc),
            (P.cover n).projection a = F.orbit x n ∧ Injective β ∧
            β ⟨0, by simp⟩ = a ∧ β ⟨1, by simp⟩ = γ.val.val a ∧
            (P.cover n).projection '' range β = (D n).leaf (F.orbit x n) := by
  obtain ⟨G, H, c, D, u, hG, hg, hc, hi, ht, hf, hD, hhol, hnon, hu, hcompact⟩ :=
    P.exists_eventually_jordan_descended_coordinates hF hthin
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
  intro x hx
  obtain ⟨a, ha, hax⟩ := hcover n ⟨x, hx, rfl⟩
  have haL : a ∈ L := by
    change RiemannDynamics.hyperbolicDistDisk 0 (a : ℂ) ≤ B
    change RiemannDynamics.hyperbolicDistDisk 0 (a : ℂ) < B at ha
    exact ha.le
  obtain ⟨hlevel, hcpt, γ, β, hβ, h0, h1, heq⟩ := hn a haL
  rw [hax] at hlevel hcpt heq
  exact ⟨hlevel, hcpt, a, γ, β, hax, hβ, h0, h1, heq⟩

end MCWDClassification.PreferredDiscLift


