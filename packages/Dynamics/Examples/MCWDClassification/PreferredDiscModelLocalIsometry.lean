module
public import MCWDClassification.CompactOrbitDiscBounds
public import MCWDClassification.PreferredMapIdentity
public import MCWDClassification.PointedDiscNormality

@[expose] public section
open Set Metric Filter Function AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- A fixed hyperbolic disc sublevel has one Euclidean norm bound below
one, by the already checked compactness of disc distance sublevels. -/
theorem exists_norm_bound_of_disc_sublevel {R : ℝ} (hR : 0 ≤ R) :
    ∃ s : ℝ, s < 1 ∧ ∀ a : unitDisc,
      RiemannDynamics.hyperbolicDistDisk 0 (a : ℂ) ≤ R → ‖(a : ℂ)‖ ≤ s := by
  let K := {a : unitDisc | RiemannDynamics.hyperbolicDistDisk 0 (a : ℂ) ≤ R}
  have hK : IsCompact K := disc_sublevel_isCompact discZero R
  have hne : K.Nonempty := by
    refine ⟨discZero, ?_⟩
    change RiemannDynamics.hyperbolicDistDisk (0 : ℂ) 0 ≤ R
    simpa only [RiemannDynamics.hyperbolicDistDisk_self] using hR
  obtain ⟨a, _, hmax⟩ := hK.exists_isMaxOn hne continuous_subtype_val.norm.continuousOn
  exact ⟨‖(a : ℂ)‖, mem_ball_zero_iff.mp a.property, fun b hb => hmax hb⟩

namespace PreferredDiscLift
variable {F : HyperbolicSystem} {z : F.U 0}

/-- The author's direct compact/lift argument for the model in Theorem1.6.
The coordinate q_n records the universal covering in the bounded planar
model; it reflects equality of covering images. Injectivity of the actual
model maps on discs increasing to D forces every sufficiently short target
lift to end at the prescribed source point. The threshold is uniform on
each compact initial set. -/
theorem locallyEventuallyIsometric_of_disc_models
    (P : PreferredDiscLift F z) (hiso : F.InfinitesimallyEventuallyIsometric)
    (q : ℕ → unitDisc → unitDisc)
    (hq : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (q n))
    (hq0 : ∀ n, q n discZero = discZero)
    (hfaithful : ∀ n a b, q n a = q n b ↔ (P.cover n).projection a = (P.cover n).projection b)
    (B : ℕ → ℂ → ℂ) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 1))
    (hinj : ∀ n, InjOn (B n) (ball (0 : ℂ) (r n)))
    (hsem : ∀ n a, B n (q n a) = (q (n + 1) (P.map n a) : ℂ)) :
    F.LocallyEventuallyIsometric := by
  intro K hK
  obtain ⟨R, hR, hcover⟩ := P.exists_uniform_disc_cover_of_compact_orbits K hK
  obtain ⟨s, hs, hnorm⟩ := exists_norm_bound_of_disc_sublevel (R := 3 * R) (by positivity)
  have hlarge : ∀ᶠ n in atTop, s < r n := hr.eventually (lt_mem_nhds hs)
  have hid := P.infinitesimallyEventuallyIsometric_iff_eventually_map_id.mp hiso
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlarge.and hid)
  have hdist : ∀ n (x y : F.U 0), F.orbitDistance n x y =
      coverDistance (P.cover n) (F.orbit x n) (F.orbit y n) := by
    intro n x y
    exact coverDistance_independent (F.discCover n) (P.cover n) _ _
  have hstep : ∀ n ≥ N, ∀ x ∈ K, ∀ y ∈ K,
      F.orbitDistance (n + 1) x y = F.orbitDistance n x y := by
    intro n hn x hx y hy
    have hsr := (hN n hn).1
    have hidn := (hN n hn).2
    obtain ⟨a, haR, ha⟩ := hcover n (mem_image_of_mem _ hx)
    obtain ⟨c, hcR, hc⟩ := hcover n (mem_image_of_mem _ hy)
    change RiemannDynamics.hyperbolicDistDisk 0 (a : ℂ) < R at haR
    change RiemannDynamics.hyperbolicDistDisk 0 (c : ℂ) < R at hcR
    have hproj : ∀ u : unitDisc, (P.cover (n + 1)).projection u =
        F.map n ((P.cover n).projection u) := by
      intro u
      have H := congrFun (P.intertwines n) u
      simpa only [comp_apply, hidn, id_eq] using H.symm
    have ha' : (P.cover (n + 1)).projection a = F.orbit x (n + 1) := by
      rw [hproj, ha]
      rfl
    have hc' : (P.cover (n + 1)).projection c = F.orbit y (n + 1) := by
      rw [hproj, hc]
      rfl
    obtain ⟨b, hb, hbd⟩ := exists_minimising_lift (P.cover (n + 1)) a (F.orbit y (n + 1))
    have hdb : RiemannDynamics.hyperbolicDistDisk (a : ℂ) b =
        F.orbitDistance (n + 1) x y := by
      rw [hdist (n + 1), ← ha']
      exact hbd.symm
    have hdn : F.orbitDistance n x y ≤ RiemannDynamics.hyperbolicDistDisk (a : ℂ) c := by
      rw [hdist n, ← ha, ← hc]
      exact coverDistance_le (P.cover n) a c
    have htac := RiemannDynamics.hyperbolicDistDisk_triangle a.property discZero.property c.property
    rw [RiemannDynamics.hyperbolicDistDisk_comm (a : ℂ) (discZero : ℂ)] at htac
    simp only [show (discZero : ℂ) = 0 from rfl] at htac
    have hdnR : F.orbitDistance n x y < 2 * R := by linarith
    have hdbR : RiemannDynamics.hyperbolicDistDisk (a : ℂ) b < 2 * R :=
      hdb ▸ (F.orbitDistance_succ_le n x y).trans_lt hdnR
    have htb := RiemannDynamics.hyperbolicDistDisk_triangle discZero.property a.property b.property
    simp only [show (discZero : ℂ) = 0 from rfl] at htb
    have hbR : RiemannDynamics.hyperbolicDistDisk 0 (b : ℂ) ≤ 3 * R := by linarith
    have hc3R : RiemannDynamics.hyperbolicDistDisk 0 (c : ℂ) ≤ 3 * R := by linarith
    have hqb : (q n b : ℂ) ∈ ball (0 : ℂ) (r n) := mem_ball_zero_iff.mpr
      (((pointed_discMap_norm_le (q n) (hq n) (hq0 n) b).trans (hnorm b hbR)).trans_lt hsr)
    have hqc : (q n c : ℂ) ∈ ball (0 : ℂ) (r n) := mem_ball_zero_iff.mpr
      (((pointed_discMap_norm_le (q n) (hq n) (hq0 n) c).trans (hnorm c hc3R)).trans_lt hsr)
    have hnext : q (n + 1) b = q (n + 1) c :=
      (hfaithful (n + 1) b c).mpr (hb.trans hc'.symm)
    have htrans : ∀ u, B n (q n u) = (q (n + 1) u : ℂ) := by
      intro u
      simpa only [hidn, id_eq] using hsem n u
    have hbc : q n b = q n c := Subtype.ext (hinj n hqb hqc
      ((htrans b).trans ((congrArg Subtype.val hnext).trans (htrans c).symm)))
    have hbsource : (P.cover n).projection b = F.orbit y n :=
      ((hfaithful n b c).mp hbc).trans hc
    apply le_antisymm (F.orbitDistance_succ_le n x y)
    rw [hdist n, ← ha, ← hbsource, ← hdb]
    exact coverDistance_le (P.cover n) a b
  refine ⟨N, ?_⟩
  intro x hx y hy hne
  refine ⟨F.orbitDistance N x y, ?_, ?_⟩
  · exact coverDistance_pos_of_ne (F.discCover N) (fun he => hne ⟨N, he⟩)
  · intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (hstep n hn x hx y hy).trans ih

end PreferredDiscLift
end MCWDClassification
