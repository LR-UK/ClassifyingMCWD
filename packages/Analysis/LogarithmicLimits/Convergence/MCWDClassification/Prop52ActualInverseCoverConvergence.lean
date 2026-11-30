module
public import MCWDClassification.Prop52ActualCoverConvergence
public import MCWDClassification.Prop52ActualCompactCoverKernel
public import MCWDClassification.Prop52VaryingImageStability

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

/-- Compact inverse stability for the SAME actual cover maps. The varying
sources exhaust the retained full domain by the proved geometric kernel;
Rouche preimage stability supplies inverse points and their uniform limit. -/
theorem actual_cover_compact_inverse_stability
    (B : ActualPrimitiveCoverFamily C N) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (hrec : ∀ n x, u n x = u (n+1) (F.map n x))
    (hnon : ¬ ∃ q : ℝ, ∀ x : F.U 0, u 0 x = q)
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a)
    (K : Set ℂ) (hK : IsCompact K) (hKt : K ⊆ (retainedPlaneChart A hc).target)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, K ⊆ (B.cover n).target ∧
      ∀ a ∈ K, dist ((B.cover n).symm a) a < ε := by
  classical
  let Q (n : ℕ) : Prop := (B.cover n).source = C.maximalRoundPreimage N n ∧
    DifferentiableOn ℂ (B.cover n) (B.cover n).source
  let U (n : ℕ) : Set ℂ := if Q n then (B.cover n).source else ∅
  have hQ : ∀ᶠ n in atTop, Q n := by
    filter_upwards [B.data] with n hn
    obtain ⟨_,hs,_,_,hd,_⟩ := hn
    exact ⟨hs,hd⟩
  have hf : ∀ n, AnalyticOnNhd ℂ (B.cover n : ℂ → ℂ) (U n) := by
    intro n
    by_cases hn : Q n
    · simpa only [U,ite_eq_left hn] using hn.2.analyticOnNhd (B.cover n).open_source
    · simp only [U,ite_eq_right hn,analyticOnNhd_empty]
  have hU : ∀ L : Set ℂ, IsCompact L → L ⊆ (retainedPlaneChart A hc).target →
      ∀ᶠ n in atTop, L ⊆ U n := by
    intro L hL hLt
    filter_upwards [hQ,C.eventually_compact_subset_maximalRoundPreimage hc u hu D hD N L hL hLt] with n hn hLn
    simpa only [U,ite_eq_left hn,hn.1] using hLn
  have hconv := (B.actual_raw_and_full_cover_tendsto_identity hc hu hrec hnon hD).2
  have hpre := prop52_compact_source_inverse_stability_varying_domains
    (retainedPlaneChart A hc).open_target (fun n => (B.cover n : ℂ → ℂ)) id U hf hU
    analyticOnNhd_id (injOn_id _) hconv K hK hKt ε hε
  filter_upwards [hpre,hQ] with n hn hqn
  have hnear (a : ℂ) (ha : a ∈ K) :
      a ∈ (B.cover n).target ∧ dist ((B.cover n).symm a) a < ε := by
    obtain ⟨b,hb,heq,hbclose⟩ := hn a ha
    have hbS : b ∈ (B.cover n).source := by simpa only [U,ite_eq_left hqn] using hb
    have heq' : B.cover n b = a := heq
    have haT : a ∈ (B.cover n).target := heq' ▸ (B.cover n).map_source hbS
    have hi : (B.cover n).symm a = b := by
      rw [← heq']; exact (B.cover n).left_inv hbS
    exact ⟨haT,by simpa only [hi,dist_comm] using hbclose⟩
  exact ⟨fun a ha => (hnear a ha).1,fun a ha => (hnear a ha).2⟩

/-- The SAME actual inverse cover maps converge to identity locally uniformly
on the retained full strip/half-plane. Inverse convergence is derived. -/
theorem actual_inverse_cover_tendsto_identity
    (B : ActualPrimitiveCoverFamily C N) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (hrec : ∀ n x, u n x = u (n+1) (F.map n x))
    (hnon : ¬ ∃ q : ℝ, ∀ x : F.U 0, u 0 x = q)
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a) :
    TendstoLocallyUniformlyOn (fun n => ((B.cover n).symm : ℂ → ℂ)) id
      atTop (retainedPlaneChart A hc).target := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact (retainedPlaneChart A hc).open_target).mpr
  intro K hKt hK
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [B.actual_cover_compact_inverse_stability hc hu hrec hnon hD K hK hKt ε hε] with n hn
  intro a ha
  simpa only [id_eq,dist_comm] using hn.2 a ha

/-- The exact negative-exponential preimages of the author's ONE maximal
round regions contain every compact part of the retained full domain. -/
theorem actual_exponential_preimage_compact_kernel
    (B : ActualPrimitiveCoverFamily C N) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (hrec : ∀ n x, u n x = u (n+1) (F.map n x))
    (hnon : ¬ ∃ q : ℝ, ∀ x : F.U 0, u 0 x = q)
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a)
    (K : Set ℂ) (hK : IsCompact K) (hKt : K ⊆ (retainedPlaneChart A hc).target) :
    ∀ᶠ n in atTop, K ⊆ (fun ζ : ℂ => translationExp (C.period n) (-ζ)) ⁻¹'
      prop52MaximalRoundRegion (N.planeDomain (n+A.cutoff)) := by
  filter_upwards [B.data,B.actual_cover_compact_inverse_stability hc hu hrec hnon hD K hK hKt 1 zero_lt_one]
    with n hn hk
  exact hn.2.2.1 ▸ hk.1
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData.ActualPrimitiveCoverFamily
