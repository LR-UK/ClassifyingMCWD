module
public import MCWDClassification.Prop52ActualOrbitLeafCompactLifts
public import MCWDClassification.Prop52JordanRadialEnclosures
public import MCWDClassification.Prop52ActualOrbitHeights

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
namespace MCWDClassification.PreferredDiscLift.AnnularCoordinateData

/-- Source height ordering(d) also rules out every cofinal SUBSEQUENCE of the NEGATIVE harmonic scaled-log
limit for the actual normalized plane maps, for any positive scales. This
uses whole-leaf compact representatives and the existing filled-hull radius
bound. No orientation or positive-limit conclusion is supplied as an input. -/
theorem prop52_height_order_forbids_negative_scaled_log_subsequence
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (hrec : ∀ n x, u n x = u (n+1) (F.map n x))
    (D : ∀ n, SingularAnalyticFoliation (F.U n))
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a)
    (N : Prop52NormalizedPlaneData F z u D)
    (x y : F.U 0) (hxy : u 0 y < u 0 x) (t : ℕ → ℝ)
    (ht : ∀ᶠ n in atTop, 0 < t n)
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) :
    ¬ TendstoLocallyUniformly
      (fun n (a : unitDisc) => t (φ n) * Real.log ‖N.embedding (φ n+A.cutoff)
        ((P.cover (φ n+A.cutoff)).projection a)‖ / (2*Real.pi))
      (fun a : unitDisc => 1-(c a).im/(c discZero).im) atTop := by
  intro hneg
  have hb : 0 < u 0 z := by
    rw [A.prop52_base_height_eq u hu hrec]
    exact A.prop52_coordinate_im_pos discZero
  have hbase := A.prop52_base_height_eq u hu hrec
  have hvalue (n : ℕ) (v : F.U 0) : u n (F.orbit v n) = u 0 v := by
    induction n with
    | zero => rfl
    | succ n ih => rw [F.orbit_succ, ← hrec n]; exact ih
  let K : Set (F.U 0) := {x,y}
  have hK : IsCompact K := (isCompact_singleton : IsCompact ({x} : Set (F.U 0))).union isCompact_singleton
  obtain ⟨R, _, hR1, hwhole⟩ := A.prop52_compact_orbit_whole_leaves_fixed_disc u hu D hD K hK
  let L : Set unitDisc := {a | ‖(a : ℂ)‖ ≤ R}
  have hL : IsCompact L := isCompact_disc_norm_sublevel R hR1
  let ε : ℝ := (u 0 x / u 0 z - u 0 y / u 0 z)/8
  have hε : 0 < ε := div_pos
    (sub_pos.mpr ((div_lt_div_iff_of_pos_right hb).mpr hxy)) (by norm_num)
  have hgap : u 0 x/u 0 z-u 0 y/u 0 z = 8*ε := by dsimp only [ε]; ring
  have hU := (tendstoLocallyUniformly_iff_forall_isCompact.mp hneg) L hL
  have hcoords := (annular_endpoint_coordinates_tendstoUniformlyOn G A.limit_identity
    (fun _ => 1) tendsto_const_nhds c c.continuous L hL).1
  have hclose := (tendsto_add_atTop_nat A.cutoff).eventually
    ((Metric.tendstoUniformlyOn_iff.mp hcoords) (ε*u 0 z) (mul_pos hε hb))
  have horder := (tendsto_add_atTop_nat A.cutoff).eventually (N.height_order x y hxy)
  have hAll := (hφ.eventually hwhole).and ((hφ.eventually ht).and ((hφ.eventually horder).and ((hφ.eventually hclose).and
    ((Metric.tendstoUniformlyOn_iff.mp hU) ε hε))))
  obtain ⟨k, hn, htn, hord, hc, hh⟩ := hAll.exists
  let n := φ k
  let Hn : unitDisc → ℝ := fun a => t n * Real.log ‖N.embedding (n+A.cutoff)
    ((P.cover (n+A.cutoff)).projection a)‖/(2*Real.pi)
  have herr (a : unitDisc) (ha : a ∈ L) :
      |Hn a-(1-u (n+A.cutoff) ((P.cover (n+A.cutoff)).projection a)/u 0 z)| < 2*ε := by
    have h₁ : |Hn a-(1-(c a).im/u 0 z)| < ε := by
      simpa only [Hn, hbase, Real.dist_eq, abs_sub_comm] using hh a ha
    have hsmall : |(c a).im-u (n+A.cutoff) ((P.cover (n+A.cutoff)).projection a)| < ε*u 0 z := by
      rw [hu]
      exact (Complex.abs_im_le_norm (c a-c (G (n+A.cutoff) a))).trans_lt
        (by simpa only [dist_eq_norm, Complex.sub_im] using hc a ha)
    have h₂ : |(1-(c a).im/u 0 z)-(1-u (n+A.cutoff) ((P.cover (n+A.cutoff)).projection a)/u 0 z)| < ε := by
      have heq : (1-(c a).im/u 0 z)-(1-u (n+A.cutoff) ((P.cover (n+A.cutoff)).projection a)/u 0 z) =
          -((c a).im-u (n+A.cutoff) ((P.cover (n+A.cutoff)).projection a))/u 0 z := by ring
      rw [heq, abs_div, abs_neg, abs_of_pos hb]
      exact (div_lt_iff₀ hb).mpr hsmall
    exact (abs_sub_le (Hn a) (1-(c a).im/u 0 z) _).trans_lt (by linarith)
  have hxK : x ∈ K := by simp [K]
  have hyK : y ∈ K := by simp [K]
  have hX := hn x hxK
  have hY := hn y hyK
  let leaf := (D (n+A.cutoff)).leaf (F.orbit x (n+A.cutoff))
  have hleafne : leaf.Nonempty := ⟨_, (D (n+A.cutoff)).point_mem _⟩
  have hfn : Continuous (fun v : F.U (n+A.cutoff) => ‖N.embedding (n+A.cutoff) v‖) :=
    (N.open_embedding (n+A.cutoff)).continuous.norm
  obtain ⟨q, hq, hmax⟩ := hX.2.1.exists_isMaxOn hleafne hfn.continuousOn
  have hpointy : F.orbit y (n+A.cutoff) ∈ (D (n+A.cutoff)).leaf (F.orbit y (n+A.cutoff)) :=
    (D (n+A.cutoff)).point_mem _
  obtain ⟨a, ha, haq⟩ := hX.2.2 hq
  obtain ⟨b, hbL, hby⟩ := hY.2.2 hpointy
  have hqheight : u (n+A.cutoff) q = u 0 x := by
    have hq' : q ∈ levelComponent (u (n+A.cutoff)) (F.orbit x (n+A.cutoff)) := hX.1 ▸ hq
    exact (levelComponent_subset _ _ hq').trans (hvalue _ _)
  have hax := herr a ha
  have hby' := herr b hbL
  rw [haq, hqheight] at hax
  rw [hby, hvalue] at hby'
  have hnorm : ‖N.embedding (n+A.cutoff) (F.orbit y (n+A.cutoff))‖ ≤ ‖N.embedding (n+A.cutoff) q‖ := by
    have hyinside := hord (mem_image_of_mem (N.embedding (n+A.cutoff)) hpointy)
    have hbound := prop52_filledHull_subset_closedBall_of_norm_le
      (hleafne.image (N.embedding (n+A.cutoff))) ‖N.embedding (n+A.cutoff) q‖
      (by rintro w ⟨v,hv,rfl⟩; exact hmax hv) hyinside.1
    exact mem_closedBall_zero_iff.mp hbound
  have hlog := Real.log_le_log (norm_pos_iff.mpr (N.avoids_zero _ _)) hnorm
  have hHle : Hn b ≤ Hn a := by
    change t n * Real.log ‖N.embedding (n+A.cutoff) ((P.cover (n+A.cutoff)).projection b)‖/(2*Real.pi) ≤
      t n * Real.log ‖N.embedding (n+A.cutoff) ((P.cover (n+A.cutoff)).projection a)‖/(2*Real.pi)
    rw [hby, haq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog htn.le) Real.two_pi_pos.le
  have hax' := (abs_lt.mp hax).2
  have hby'' := (abs_lt.mp hby').1
  linarith
end MCWDClassification.PreferredDiscLift.AnnularCoordinateData
