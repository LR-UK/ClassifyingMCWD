module
public import MCWDClassification.Prop52ActualCoverConvergence
public import MCWDClassification.Prop52ActualOrbitCoordinateLimits

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData.ActualPrimitiveCoverFamily
variable {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    {u : ∀ n, C(F.U n, ℝ)} {D : ∀ n, SingularAnalyticFoliation (F.U n)}
    {C : Prop52FullCoordinateData A} {N : Prop52NormalizedPlaneData F z u D}

/-- The author's scaled logarithm on ACTUAL surface orbits converges locally
uniformly to the SAME harmonic ratio. The scale is the already constructed
positive minimizing period; replacing it by the exact manuscript inner radius
is deliberately a separate remaining modulus-normalization step. -/
theorem actual_scaled_orbit_log_tendsto_harmonic_ratio
    (B : ActualPrimitiveCoverFamily C N) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (hrec : ∀ n x, u n x = u (n+1) (F.map n x))
    (hnon : ¬ ∃ q : ℝ, ∀ x : F.U 0, u 0 x = q)
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a) :
    TendstoLocallyUniformly
      (fun n (x : F.U 0) => C.period n *
        Real.log ‖N.embedding (n+A.cutoff) (F.orbit x (n+A.cutoff))‖/(2*Real.pi))
      (fun x => u 0 x/u 0 z-1) atTop := by
  have hraw := (B.actual_raw_and_full_cover_tendsto_identity hc hu hrec hnon hD).1
  have hrawDisc : TendstoLocallyUniformly (fun n (a : unitDisc) => B.raw n a)
      (fun a : unitDisc => (c a-c discZero)/((c discZero).im : ℂ)) atTop := by
    have h := tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe.mp hraw
    exact h.congr_right (fun a => retainedPlaneChart_at_disc hc a)
  have hheights := A.prop52_full_coordinate_heights_on_actual_orbits u hu hrec B.raw hrawDisc
  let : LocallyCompactSpace (F.U 0) := (N.open_embedding 0).locallyCompactSpace
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro K hK
  obtain ⟨R,hR,hcover,hclose⟩ := hheights K hK
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [B.data,hclose ε hε] with n hn he
  obtain ⟨ht,_,_,_,_,_,_,hE,_⟩ := hn
  intro x hx
  obtain ⟨a,ha,hpa⟩ := hcover n x hx
  have hcoord : C.coordinate n a ∈ (C.planeChart n).target := by
    rw [planeChart_target]
    exact ⟨a,a.property,rfl⟩
  have hlog := prop52_scaled_log_norm_negative_exponential (C.period n) ht.ne'
    (B.cover n (C.coordinate n a))
  rw [hE _ hcoord,C.projectedCoordinate_at_disc,hpa] at hlog
  have hnear := he x hx a ha hpa
  simpa only [hlog,Real.dist_eq,abs_sub_comm,raw] using hnear
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData.ActualPrimitiveCoverFamily
