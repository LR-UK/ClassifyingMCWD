module
public import MCWDClassification.ProperHolomorphicDegreeConstancy
public import BoundedWanderingDomains.LocalCovering

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The critical points in the specified plane domain; no point outside
that domain is counted even if the ambient derivative has a zero there. -/
def planeCriticalPoints (f : ℂ → ℂ) (U : Set ℂ) : Set ℂ :=
  U ∩ {z | deriv f z = 0}

/-- Actual critical values of the restriction, as points of the plane. -/
def planeCriticalValues (f : ℂ → ℂ) (U : Set ℂ) : Set ℂ :=
  f '' planeCriticalPoints f U

/-- Plane and subtype descriptions of the same critical-value set. -/
theorem preimage_planeCriticalValues_eq_image_restriction
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ) (hm : MapsTo f U V) :
    (Subtype.val : V → ℂ) ⁻¹' planeCriticalValues f U =
      (hm.restrict f U V) '' {x : U | deriv f x = 0} := by
  ext y
  constructor
  · rintro ⟨z, ⟨hzU, hzd⟩, hzy⟩
    exact ⟨⟨z, hzU⟩, hzd, Subtype.ext hzy⟩
  · rintro ⟨x, hxd, rfl⟩
    exact ⟨x, ⟨x.property, hxd⟩, rfl⟩

/-- The critical-value set is closed in the actual target of a proper
holomorphic restriction. This is relative closedness, not a claim that
critical values are closed in the entire ambient plane. -/
theorem isClosed_preimage_planeCriticalValues_of_proper
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ) (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hp : IsProperMap (hm.restrict f U V)) :
    IsClosed ((Subtype.val : V → ℂ) ⁻¹' planeCriticalValues f U) := by
  have ha := hf.analyticOnNhd U.isOpen
  have hderiv : Continuous (fun x : U => deriv f x) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact ((ha.deriv.continuousOn x x.property).continuousAt
      (U.isOpen.mem_nhds x.property)).comp continuous_subtype_val.continuousAt
  rw [preimage_planeCriticalValues_eq_image_restriction U V hm]
  exact hp.isClosedMap _ (isClosed_eq hderiv continuous_const)

/-- Critical values over any compact subset of the target form a finite
set. Properness supplies a compact inverse image; the compact critical-
point theorem is reused directly from BoundedOrbit. -/
theorem finite_criticalValues_over_compact_of_proper_open
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ) (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hp : IsProperMap (hm.restrict f U V))
    (ho : IsOpenMap (hm.restrict f U V)) {K : Set V} (hK : IsCompact K) :
    (K ∩ (Subtype.val : V → ℂ) ⁻¹' planeCriticalValues f U).Finite := by
  let L : Set U := (hm.restrict f U V) ⁻¹' K
  have hL : IsCompact L := hp.isCompact_preimage hK
  have hLc : IsCompact ((Subtype.val : U → ℂ) '' L) :=
    hL.image continuous_subtype_val
  have hLU : (Subtype.val : U → ℂ) '' L ⊆ (U : Set ℂ) := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hnc : ∀ z ∈ (Subtype.val : U → ℂ) '' L, ¬ EventuallyConst f (𝓝 z) := by
    intro z hz hc
    obtain ⟨c, he⟩ := hc.eventuallyEq_const
    have hez : f z = c := he.self_of_nhds
    apply not_locally_constant_of_proper_open U V hm hf hp ho (hLU hz)
    exact he.mono (fun w hw => hw.trans hez.symm)
  have hfinite := AreaDeficit.finite_local_critical_values hLc
    ((hf.analyticOnNhd U.isOpen).mono hLU) hnc
  apply Set.Finite.of_finite_image (f := (Subtype.val : V → ℂ))
  · apply hfinite.subset
    rintro _ ⟨y, ⟨hyK, z, ⟨hzU, hzd⟩, hzy⟩, rfl⟩
    refine ⟨z, ⟨?_, hzd⟩, hzy⟩
    refine ⟨⟨z, hzU⟩, ?_, rfl⟩
    change hm.restrict f U V ⟨z, hzU⟩ ∈ K
    have he : hm.restrict f U V ⟨z, hzU⟩ = y := Subtype.ext hzy
    exact he ▸ hyK
  · exact Subtype.val_injective.injOn

end MCWDClassification
