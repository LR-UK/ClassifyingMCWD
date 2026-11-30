module
public import MCWDClassification.Prop52ActualCoverConvergence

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

/-- The source height ordering determines the ACTUAL primitive period sign:
every late cover has multiplier+1. A frequent negative sign would force the
already derived positive identity limit to equal negative identity. -/
theorem eventually_multiplier_one
    (B : ActualPrimitiveCoverFamily C N) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (hrec : ∀ n x, u n x = u (n+1) (F.map n x))
    (hnon : ¬ ∃ q : ℝ, ∀ x : F.U 0, u 0 x = q)
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a) :
    ∀ᶠ n in atTop, B.multiplier n = 1 := by
  classical
  by_contra hh
  have hfreq : ∃ᶠ n in atTop, B.multiplier n ≠ 1 := not_eventually.mp hh
  obtain ⟨φ,hφ,hφj⟩ := Filter.subseq_forall_of_frequently
    (p := fun n : ℕ => B.multiplier n ≠ 1)
    (tendsto_id : Tendsto (id : ℕ → ℕ) atTop atTop) hfreq
  change Tendsto φ atTop atTop at hφ
  change ∀ n, B.multiplier (φ n) ≠ 1 at hφj
  have hfull := (B.actual_raw_and_full_cover_tendsto_identity hc hu hrec hnon hD).2
  have hfullφ : TendstoLocallyUniformlyOn (fun n => (B.cover (φ n) : ℂ → ℂ)) id
      atTop (retainedPlaneChart A hc).target := by
    intro V hV ζ hζ
    obtain ⟨T,hT,hTU⟩ := hfull V hV ζ hζ
    exact ⟨T,hT,hφ.eventually hTU⟩
  have hzero : ∀ᶠ n in atTop, B.cover (φ n) 0 = 0 := by
    filter_upwards [hφ.eventually B.data] with n hn
    exact hn.2.2.2.2.2.2.1
  have hper : ∀ᶠ n in atTop, ∀ r : ℝ,
      B.cover (φ n) ((r+C.period (φ n) : ℝ) : ℂ) =
        B.cover (φ n) (r : ℂ)+(-1 : ℤ)*(C.period (φ n) : ℂ) := by
    filter_upwards [hφ.eventually B.data] with n hn
    obtain ⟨_,_,_,_,_,_,_,_,_,hj,hp⟩ := hn
    have hjn := hj.resolve_left (hφj n)
    intro r
    have heq := hp (r : ℂ) (C.real_axis_mem_domain (φ n) r)
    simpa only [hjn,Complex.ofReal_add,zsmul_eq_mul,Complex.ofReal_mul,Complex.ofReal_intCast] using heq
  have heq := prop52_limit_linear_of_shrinking_integer_period
    (retainedPlaneChart A hc).target (retained_target_preconnected_and_real hc).1
    (retained_target_preconnected_and_real hc).2 (fun n => (B.cover (φ n) : ℂ → ℂ)) id
    (fun n => C.period (φ n)) (-1) (C.period_limit.comp hφ)
    (hφ.eventually (C.translation.mono fun _ hn => hn.1)) hzero hper hfullφ analyticOnNhd_id
  have h1 := heq ((retained_target_preconnected_and_real hc).2 1)
  norm_num at h1
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData.ActualPrimitiveCoverFamily
