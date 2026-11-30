module
public import MCWDClassification.Prop52ActualRadialEnclosingFamilies

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

/-- The SAME harmonic heights of the ENTIRE actual real fundamental curve
converge uniformly to Im(c(0)). This gives uniform interior height margins
for every point of the curve in the actual enclosing radial annuli. -/
theorem actual_real_curve_heights_tendstoUniformly
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    (C : Prop52FullCoordinateData A) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im) :
    TendstoUniformly
      (fun n (s : ℝ) => u (n + A.cutoff)
        ((P.cover (n + A.cutoff)).projection (C.realLift n s)))
      (fun _ => (c discZero).im) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  let S : Set ℂ := {w | dist w.im (c discZero).im < ε}
  have hS : IsOpen S := isOpen_lt (Complex.continuous_im.dist continuous_const) continuous_const
  have h0S : c discZero ∈ S := by
    change dist (c discZero).im (c discZero).im < ε
    simpa only [dist_self] using hε
  obtain ⟨δ, hδ, hnear⟩ := A.prop52_small_disc_maps_into_open S hS h0S
  filter_upwards [hnear, C.realLift_fundamental_small hc δ hδ, C.realLift_translation] with n hn hreal hp
  intro s
  let p : ℝ → F.U (n + A.cutoff) := fun r => (P.cover (n + A.cutoff)).projection (C.realLift n r)
  have hper : Periodic p (C.period n) := by
    intro r
    change (P.cover (n + A.cutoff)).projection (C.realLift n (r + C.period n)) = _
    rw [hp.2 r]
    exact (C.generator n).property (C.realLift n r)
  have hqr : p '' Icc (0 : ℝ) (C.period n) = range p := by
    simpa only [zero_add] using hper.image_Icc hp.1 0
  obtain ⟨r, hr, hrs⟩ := hqr.symm.subset (mem_range_self s)
  have hrQ := hn (C.realLift n r) (hreal r hr)
  change dist (c (G (n + A.cutoff) (C.realLift n r))).im (c discZero).im < ε at hrQ
  change dist (c discZero).im (u (n + A.cutoff) (p s)) < ε
  rw [← hrs]
  change dist (c discZero).im
    (u (n + A.cutoff) ((P.cover (n + A.cutoff)).projection (C.realLift n r))) < ε
  rw [hu, dist_comm]
  exact hrQ
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData
