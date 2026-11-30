module
public import MCWDClassification.ThinSystemRegularSaturations
public import MCWDClassification.CompactOrbitDiscBounds
public import MCWDClassification.AnnularEndpointConvergence

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift.AnnularCoordinateData

/-- The retained limit coordinate has positive imaginary part throughout
the actual disc. This follows from its constructed strip/half-plane model. -/
theorem prop52_coordinate_im_pos
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c) (a : unitDisc) :
    0 < (c a).im := by
  have hm : c a ∈ A.domain := by
    rw [← A.coordinate_eq]
    exact A.forward_maps a.property
  rcases A.domain_model with heq | ⟨height, heq⟩
  · rw [heq] at hm
    exact hm
  · rw [heq] at hm
    exact hm.1

/-- The same descended harmonic potential has base value equal to the
height of zero in the retained limit coordinate. No finite-stage identity
between G_n and identity is assumed. -/
theorem prop52_base_height_eq
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (hrec : ∀ n x, u n x = u (n + 1) (F.map n x)) :
    u 0 z = (c discZero).im := by
  have hvalue (n : ℕ) : u n (F.orbit z n) = u 0 z := by
    induction n with
    | zero => rfl
    | succ n ih => rw [F.orbit_succ, ← hrec n]; exact ih
  have hzero : Tendsto (fun n => G n discZero) atTop (𝓝 discZero) := by
    simpa only [id_eq] using
      (tendstoLocallyUniformlyOn_univ.mpr A.limit_identity).tendsto_at (mem_univ discZero)
  have hlim : Tendsto (fun n => (c (G n discZero)).im) atTop (𝓝 (c discZero).im) :=
    Complex.continuous_im.continuousAt.tendsto.comp
      (c.continuous.continuousAt.tendsto.comp hzero)
  have heq (n : ℕ) : (c (G n discZero)).im = u 0 z := by
    rw [← hu, P.cover_zero, hvalue]
  exact (tendsto_nhds_unique (hlim.congr (fun n => heq n)) tendsto_const_nhds).symm

/-- Actual compact orbit sets have uniformly bounded covering lifts, and
all such lifts have the author-normalised harmonic height asymptotically.
The convergence is derived from the constructed tail maps G_n -> identity;
it is not supplied as a hypothesis. -/
theorem prop52_compact_orbit_lift_heights
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (hrec : ∀ n x, u n x = u (n + 1) (F.map n x))
    (K : Set (F.U 0)) (hK : IsCompact K) :
    ∃ R : ℝ, 0 < R ∧
      (∀ n x, x ∈ K → ∃ a : unitDisc,
        RiemannDynamics.hyperbolicDistDisk 0 (a : ℂ) ≤ R ∧
        (P.cover n).projection a = F.orbit x n) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K, ∀ a : unitDisc,
        RiemannDynamics.hyperbolicDistDisk 0 (a : ℂ) ≤ R →
        (P.cover n).projection a = F.orbit x n →
        |((c a).im / u 0 z - 1) - (u 0 x / u 0 z - 1)| < ε := by
  obtain ⟨R, hR, hcover⟩ := P.exists_uniform_disc_cover_of_compact_orbits K hK
  let L : Set unitDisc := {a | RiemannDynamics.hyperbolicDistDisk 0 (a : ℂ) ≤ R}
  have hL : IsCompact L := disc_sublevel_isCompact discZero R
  have hb : 0 < u 0 z := by
    rw [A.prop52_base_height_eq u hu hrec]
    exact A.prop52_coordinate_im_pos discZero
  have hvalue (n : ℕ) (x : F.U 0) : u n (F.orbit x n) = u 0 x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [F.orbit_succ, ← hrec n]; exact ih
  have hcoords := (annular_endpoint_coordinates_tendstoUniformlyOn G A.limit_identity
    (fun _ => 1) tendsto_const_nhds c c.continuous L hL).1
  refine ⟨R, hR, ?_, ?_⟩
  · intro n x hx
    obtain ⟨a, ha, hax⟩ := hcover n (mem_image_of_mem (fun x => F.orbit x n) hx)
    exact ⟨a, ha.le, hax⟩
  · intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hcoords) (ε * u 0 z)
      (mul_pos hε hb)] with n hn
    intro x hx a ha hax
    have hheight : (c (G n a)).im = u 0 x := by
      rw [← hu, hax, hvalue]
    have hsmall : |(c a).im - u 0 x| < ε * u 0 z := by
      rw [← hheight]
      exact (Complex.abs_im_le_norm (c a - c (G n a))).trans_lt
        (by simpa only [dist_eq_norm, Complex.sub_im] using hn a ha)
    have heq : ((c a).im / u 0 z - 1) - (u 0 x / u 0 z - 1) =
        ((c a).im - u 0 x) / u 0 z := by ring
    rw [heq, abs_div, abs_of_pos hb]
    exact (div_lt_iff₀ hb).mpr hsmall

end MCWDClassification.PreferredDiscLift.AnnularCoordinateData