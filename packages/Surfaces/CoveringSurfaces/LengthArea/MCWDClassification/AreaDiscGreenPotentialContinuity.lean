module
public import MCWDClassification.AreaDiscGreenPotentialBounds
public import MCWDClassification.CompactParameterHolomorphicIntegral
public import MCWDClassification.Section5DiscFatouAdapters

@[expose] public section
open Set Filter Topology Metric MeasureTheory Complex Function
open scoped ComplexConjugate Real
noncomputable section
namespace MCWDClassification

/-- The SAME explicit averaged Green potential is continuous at every
closed-disc point outside K. An actual product neighborhood avoiding BOTH
kernel zeros is constructed by the compact tube lemma. -/
theorem compact_disc_green_potential_continuousAt_of_notMem
    {K : Set ℂ} (hK : IsCompact K) (hKdisc : K ⊆ ball 0 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) (hzK : z ∉ K) :
    ContinuousAt (fun x : ℂ => ∫ w in K,
      (Real.log ‖1-conj w*x‖-Real.log ‖x-w‖)) z := by
  let O : Set (ℂ × ℂ) := {p | 1-conj p.2*p.1 ≠ 0 ∧ p.1-p.2 ≠ 0}
  have hd : Continuous (fun p : ℂ × ℂ => 1-conj p.2*p.1) :=
    continuous_const.sub ((Complex.continuous_conj.comp continuous_snd).mul continuous_fst)
  have hn : Continuous (fun p : ℂ × ℂ => p.1-p.2) := continuous_fst.sub continuous_snd
  have hO : IsOpen O :=
    (isOpen_compl_singleton.preimage hd).inter (isOpen_compl_singleton.preimage hn)
  have hOK : ({z} : Set ℂ) ×ˢ K ⊆ O := by
    rintro ⟨x,w⟩ ⟨hx,hw⟩
    have he : x = z := hx
    subst x
    exact ⟨FunctionTheory.blaschke_denominator_ne_zero (mem_ball_zero_iff.mp (hKdisc hw)) hz,
      sub_ne_zero.mpr (fun he => hzK (by
        change z = w at he
        exact he.symm ▸ hw))⟩
  obtain ⟨U,V,hU,_hV,hzU,hKV,hprod⟩ := generalized_tube_lemma isCompact_singleton hK hO hOK
  have hzU' : z ∈ U := hzU (mem_singleton z)
  have hUK : U ×ˢ K ⊆ O := (prod_mono Subset.rfl hKV).trans hprod
  have hcont : ContinuousOn (fun p : ℂ × ℂ =>
      Real.log ‖1-conj p.2*p.1‖-Real.log ‖p.1-p.2‖) (U ×ˢ K) :=
    (hd.norm.continuousOn.log (fun p hp => norm_ne_zero_iff.mpr (hUK hp).1)).sub
      (hn.norm.continuousOn.log (fun p hp => norm_ne_zero_iff.mpr (hUK hp).2))
  exact (continuousOn_compact_parameter_integral hK hU
    (fun x w => Real.log ‖1-conj w*x‖-Real.log ‖x-w‖) hcont).continuousAt (hU.mem_nhds hzU')

/-- Continuity and the checked exact circle value give the actual zero
limit of the averaged potential at EVERY unit-circle point. -/
theorem compact_disc_green_potential_tendsto_zero_at_circle
    {K : Set ℂ} (hK : IsCompact K) (hKdisc : K ⊆ ball 0 1)
    {z : ℂ} (hz : ‖z‖ = 1) :
    Tendsto (fun x : ℂ => ∫ w in K,
      (Real.log ‖1-conj w*x‖-Real.log ‖x-w‖)) (𝓝 z) (𝓝 0) := by
  have hzK : z ∉ K := by
    intro h
    have hh := mem_ball_zero_iff.mp (hKdisc h)
    rw [hz] at hh
    exact lt_irrefl _ hh
  have hh := (compact_disc_green_potential_continuousAt_of_notMem hK hKdisc hz.le hzK).tendsto
  rw [compact_disc_green_potential_circle_zero hKdisc hz] at hh
  exact hh

/-- The ACTUAL averaged potential composed with an inner disc map has
zero radial values almost everywhere. Boundary continuity has been proved;
it is not replaced by the unit-circle identity alone. -/
theorem compact_disc_green_potential_inner_radial_zero_ae
    {K : Set ℂ} (hK : IsCompact K) (hKdisc : K ⊆ ball 0 1) (f : ℂ → ℂ)
    (hinner : ∀ᵐ θ : ℝ ∂volume.restrict (Ioc (0 : ℝ) (2*π)), ∃ v : ℂ,
      ‖v‖ = 1 ∧ Tendsto (fun r : Ico (0 : ℝ) 1 => f ((r : ℂ)*circleMap 0 1 θ))
        radialApproach (𝓝 v)) :
    ∀ᵐ θ : ℝ ∂volume.restrict (Ioc (0 : ℝ) (2*π)),
      Tendsto (fun r : Ico (0 : ℝ) 1 => ∫ w in K,
        (Real.log ‖1-conj w*f ((r : ℂ)*circleMap 0 1 θ)‖-
          Real.log ‖f ((r : ℂ)*circleMap 0 1 θ)-w‖)) radialApproach (𝓝 0) := by
  filter_upwards [hinner] with θ hθ
  obtain ⟨v,hv,hlim⟩ := hθ
  exact (compact_disc_green_potential_tendsto_zero_at_circle hK hKdisc hv).comp hlim

end MCWDClassification
