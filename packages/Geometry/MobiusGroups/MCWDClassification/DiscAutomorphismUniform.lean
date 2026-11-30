module
public import MCWDClassification.DiscAutomorphismCircle
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section
open Set Function Metric Topology Filter
open scoped Manifold ComplexConjugate
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

abbrev ClosedDisc := ↥(closedBall (0 : ℂ) 1)
instance : CompactSpace ClosedDisc := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)

def discAutClosedFormula (e : DiscAut) (z : ClosedDisc) : ℂ :=
  (discAutCircle e : ℂ) * (((z : ℂ) - (e.val.symm discZero : ℂ)) /
    (1 - conj (e.val.symm discZero : ℂ) * (z : ℂ)))

theorem discAutClosed_denominator_ne (e : DiscAut) (z : ClosedDisc) :
    1 - conj (e.val.symm discZero : ℂ) * (z : ℂ) ≠ 0 := by
  apply norm_ne_zero_iff.mp
  have ha : ‖(e.val.symm discZero : ℂ)‖ < 1 :=
    mem_ball_zero_iff.mp (e.val.symm discZero).property
  have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
  have hb := discAut_denominator_lower_bound (e.val.symm discZero : ℂ) (z : ℂ) hz
  exact ne_of_gt (by linarith)

/-- The rational formula is jointly continuous even on the boundary circle. -/
theorem continuous_discAutClosedFormula :
    Continuous (fun p : DiscAut × ClosedDisc => discAutClosedFormula p.1 p.2) := by
  have hu := (continuous_subtype_val.comp continuous_discAutCircle).comp
    (continuous_fst : Continuous (fun p : DiscAut × ClosedDisc => p.1))
  have ha := (continuous_subtype_val.comp continuous_discAut_center).comp
    (continuous_fst : Continuous (fun p : DiscAut × ClosedDisc => p.1))
  have hz : Continuous (fun p : DiscAut × ClosedDisc => (p.2 : ℂ)) :=
    continuous_subtype_val.comp continuous_snd
  exact hu.mul ((hz.sub ha).div
    (continuous_const.sub ((Complex.continuous_conj.comp ha).mul hz))
    (fun p => discAutClosed_denominator_ne p.1 p.2))

/-- Continuous extension of a holomorphic disc automorphism to the closed disc. -/
def discAutClosedMap (e : DiscAut) : C(ClosedDisc, ℂ) :=
  ⟨discAutClosedFormula e,
    continuous_discAutClosedFormula.comp (continuous_const.prodMk continuous_id)⟩

theorem discAutClosedMap_agrees (e : DiscAut) (z : unitDisc) :
    discAutClosedMap e ⟨z, ball_subset_closedBall z.property⟩ = (e.val z : ℂ) :=
  (discAutCircle_spec e z).symm

/-- Continuity into maps on the compact closed disc; this supplies one
direction of the comparison with uniform convergence. -/
theorem continuous_discAutClosedMap : Continuous discAutClosedMap :=
  ContinuousMap.continuous_of_continuous_uncurry _ continuous_discAutClosedFormula

/-- Auxiliary convergence implies Euclidean uniform convergence on the closed disc. -/
theorem discAut_tendstoUniformly_closed {ι : Type*} {l : Filter ι}
    {e : ι → DiscAut} {e₀ : DiscAut} (h : Tendsto e l (𝓝 e₀)) :
    TendstoUniformly (fun i z => discAutClosedMap (e i) z) (discAutClosedMap e₀) l :=
  ContinuousMap.tendsto_iff_tendstoUniformly.mp
    ((continuous_discAutClosedMap.tendsto e₀).comp h)

/-- In particular, convergence is uniform on the entire open disc. -/
theorem discAut_tendstoUniformly {ι : Type*} {l : Filter ι}
    {e : ι → DiscAut} {e₀ : DiscAut} (h : Tendsto e l (𝓝 e₀)) :
    TendstoUniformly (fun i (z : unitDisc) => (e i).val z |>.val)
      (fun z : unitDisc => (e₀.val z : ℂ)) l := by
  have ht := (discAut_tendstoUniformly_closed h).comp
    (fun z : unitDisc => (⟨z, ball_subset_closedBall z.property⟩ : ClosedDisc))
  simpa only [Function.comp_def, discAutClosedMap_agrees] using ht

end MCWDClassification

