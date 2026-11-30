module
public import MCWDClassification.HolomorphicFibreMultiplicity
public import MCWDClassification.PlaneRestrictionMaps
public import Mathlib.Topology.Algebra.Module.Cardinality

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Convert finiteness of the actual proper restriction's fibre back to
its set of points in the plane. The point is required to lie in the
specified target, so no value outside that target is silently included. -/
theorem plane_fibre_finite_of_proper_open
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ) (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hp : IsProperMap (hm.restrict f U V))
    (ho : IsOpenMap (hm.restrict f U V)) (y : V) :
    ((U : Set ℂ) ∩ f ⁻¹' {(y : ℂ)}).Finite := by
  have hr := finite_fibre_of_proper_open_holomorphic (X := U) (Y := V) hp ho
    (plane_restriction_mdifferentiable U V hm hf) y
  have he : (Subtype.val : U → ℂ) '' ((hm.restrict f U V) ⁻¹' {y}) =
      (U : Set ℂ) ∩ f ⁻¹' {(y : ℂ)} := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.property, congrArg Subtype.val hx⟩
    · intro hz
      refine ⟨⟨z, hz.1⟩, ?_, rfl⟩
      exact Subtype.ext hz.2
  exact he ▸ hr.image Subtype.val

/-- A proper open holomorphic restriction cannot have a constant germ:
a finite fibre cannot contain a plane neighbourhood. The latter fact is
reused from Mathlib's density of the complement of a countable set. -/
theorem not_locally_constant_of_proper_open
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ) (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hp : IsProperMap (hm.restrict f U V))
    (ho : IsOpenMap (hm.restrict f U V)) {z : ℂ} (hz : z ∈ U) :
    ¬ ∀ᶠ w in 𝓝 z, f w = f z := by
  intro hc
  have hfin := plane_fibre_finite_of_proper_open U V hm hf hp ho ⟨f z, hm hz⟩
  have hn : ((U : Set ℂ) ∩ f ⁻¹' {f z}) ∈ 𝓝 z :=
    inter_mem (U.isOpen.mem_nhds hz) hc
  obtain ⟨O, hO, hOo, hzO⟩ := mem_nhds_iff.mp hn
  obtain ⟨w, hwO, hwc⟩ := (hfin.countable.dense_compl ℂ).inter_open_nonempty O hOo ⟨z, hzO⟩
  exact hwc (hO hwO)

/-- Proper open holomorphic plane restrictions have finite weighted
analytic count at every target point, not merely finite ordinary fibres. -/
theorem fibreMultiplicity_ne_top_of_proper_open
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ) (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hp : IsProperMap (hm.restrict f U V))
    (ho : IsOpenMap (hm.restrict f U V)) (y : V) :
    fibreMultiplicity f U y ≠ ⊤ := by
  apply fibreMultiplicity_ne_top_of_finite
    (plane_fibre_finite_of_proper_open U V hm hf hp ho y)
  intro z hz
  exact not_locally_constant_of_proper_open U V hm hf hp ho hz.1

/-- On a nonempty source and connected target the same analytic count is
positive, because the proper open map is onto. Constancy of the positive
finite count remains a separate analytic step. -/
theorem fibreMultiplicity_pos_of_proper_open
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ)
    [Nonempty U] [PreconnectedSpace V] (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hp : IsProperMap (hm.restrict f U V))
    (ho : IsOpenMap (hm.restrict f U V)) (y : V) :
    0 < fibreMultiplicity f U y := by
  obtain ⟨z, hz⟩ := surjective_of_proper_open hp ho y
  exact lt_of_lt_of_le (localMultiplicity_pos ((hf.analyticOnNhd U.isOpen) z z.property))
    (localMultiplicity_le_fibreMultiplicity z.property (congrArg Subtype.val hz))

end MCWDClassification
