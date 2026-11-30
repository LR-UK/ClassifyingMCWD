module
public import MCWDClassification.Prop52ActualInverseCoverConvergence
public import MCWDClassification.Prop52ActualPositivePeriodOrientation

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Manifold Topology
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData.ActualPrimitiveCoverFamily
variable {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    {u : ∀ n, C(F.U n, ℝ)} {D : ∀ n, SingularAnalyticFoliation (F.U n)}
    {C : Prop52FullCoordinateData A} {N : Prop52NormalizedPlaneData F z u D}

/-- The SAME actual inverse covering commutes with the SAME positive
period. Source component invariance is proved earlier and retained here. -/
theorem eventually_actual_inverse_period
    (B : ActualPrimitiveCoverFamily C N) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (hrec : ∀ n x, u n x = u (n+1) (F.map n x))
    (hnon : ¬ ∃ q : ℝ, ∀ x : F.U 0, u 0 x = q)
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a) :
    ∀ᶠ n in atTop, ∀ ζ ∈ (B.cover n).target,
      (B.cover n).symm (ζ+(C.period n : ℂ)) = (B.cover n).symm ζ+(C.period n : ℂ) := by
  obtain ⟨ρ,hρ,hstrip⟩ := C.exists_actual_maximal_round_preimage_strip_and_periods hc u hu D hD N
  filter_upwards [B.data,B.eventually_multiplier_one hc hu hrec hnon hD,hstrip] with n hn hj hs
  obtain ⟨ht,hsource,_,_,_,_,_,_,_,_,hper⟩ := hn
  intro ζ hζ
  let a : ℂ := (B.cover n).symm ζ
  have ha : a ∈ C.maximalRoundPreimage N n := by
    rw [←hsource]
    exact (B.cover n).map_target hζ
  have hat : a+(C.period n : ℂ) ∈ (B.cover n).source := by
    rw [hsource,←hs.2.2.2.1]
    exact ⟨a,ha,rfl⟩
  have hafull : a ∈ (C.planeChart n).target := (connectedComponentIn_subset _ _ ha).1
  have heq : B.cover n (a+(C.period n : ℂ)) = ζ+(C.period n : ℂ) := by
    rw [hper a hafull,hj,one_zsmul]
    exact congrArg (fun w : ℂ => w+(C.period n : ℂ)) ((B.cover n).right_inv hζ)
  rw [←heq]
  exact (B.cover n).left_inv hat
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData.ActualPrimitiveCoverFamily
