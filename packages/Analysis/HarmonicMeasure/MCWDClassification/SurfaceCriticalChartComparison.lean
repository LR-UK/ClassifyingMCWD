module
public import MCWDClassification.FixedSurfaceCriticalCoordinates
public import MCWDClassification.SurfaceRegularLocalInverse
public import TauCeti.Analysis.Complex.Conformal.LocalDegree

@[expose] public section
open Set Function Filter
open scoped Topology Manifold
namespace MCWDClassification
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
  [IsManifold 𝓘(ℂ) 1 N]

/-- A local inverse forces a nonzero derivative in any valid fixed charts. -/
theorem fixed_chart_deriv_ne_zero_of_local_homeomorph
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (p : M) (q : N) (x : M)
    (hx : x ∈ (chartAt ℂ p).source) (hfx : f x ∈ (chartAt ℂ q).source)
    (e : OpenPartialHomeomorph M N) (he : (e : M → N) = f) (hxe : x ∈ e.source) :
    deriv (chartAt ℂ q ∘ f ∘ (chartAt ℂ p).symm) (chartAt ℂ p x) ≠ 0 := by
  let c := chartAt ℂ p
  let d := chartAt ℂ q
  let W := c.target ∩ c.symm ⁻¹' (e.source ∩ f ⁻¹' d.source)
  have hWo : IsOpen W := c.symm.isOpen_inter_preimage
    (e.open_source.inter (d.open_source.preimage hf.continuous))
  have hxW : c x ∈ W := by
    refine ⟨c.map_source hx, ?_⟩
    change c.symm (c x) ∈ e.source ∩ f ⁻¹' d.source
    rw [c.left_inv hx]
    exact ⟨hxe, hfx⟩
  have hdiff : DifferentiableOn ℂ (d ∘ f ∘ c.symm) W := by
    intro w hw
    exact ((analyticOnNhd_fixed_surface_coordinates f hf p q) w
      ⟨hw.1, hw.2.2⟩).differentiableAt.differentiableWithinAt
  have hinj : InjOn (d ∘ f ∘ c.symm) W := by
    intro a ha b hb hab
    apply c.symm.injOn ha.1 hb.1
    apply e.injOn ha.2.1 hb.2.1
    rw [he]
    exact d.injOn ha.2.2 hb.2.2 hab
  exact TauCeti.deriv_ne_zero_of_injOn hdiff hWo hinj hxW

/-- A nonzero derivative in fixed charts gives an actual local inverse
on the surfaces, by the complex inverse-function theorem. -/
theorem local_homeomorph_of_fixed_chart_deriv_ne_zero
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (p : M) (q : N) (x : M)
    (hx : x ∈ (chartAt ℂ p).source) (hfx : f x ∈ (chartAt ℂ q).source)
    (hd : deriv (chartAt ℂ q ∘ f ∘ (chartAt ℂ p).symm) (chartAt ℂ p x) ≠ 0) :
    ∃ e : OpenPartialHomeomorph M N, x ∈ e.source ∧ (e : M → N) = f := by
  let c := chartAt ℂ p
  let d := chartAt ℂ q
  have hc : c x ∈ c.target := c.map_source hx
  have hv : c x ∈ c.target ∩ c.symm ⁻¹' (f ⁻¹' d.source) := by
    refine ⟨hc, ?_⟩
    change f (c.symm (c x)) ∈ d.source
    rw [c.left_inv hx]
    exact hfx
  have ha := analyticOnNhd_fixed_surface_coordinates f hf p q (c x) hv
  have hs := ha.hasStrictDerivAt.hasStrictFDerivAt_equiv hd
  have hg : IsLocalHomeomorphOn ((d ∘ f) ∘ c.symm) {c x} := by
    intro y hy
    obtain rfl := mem_singleton_iff.mp hy
    exact ⟨hs.toOpenPartialHomeomorph (d ∘ f ∘ c.symm),
      hs.mem_toOpenPartialHomeomorph_source, rfl⟩
  have hci : IsLocalHomeomorphOn c.symm {c x} :=
    (IsLocalHomeomorphOn.OpenPartialHomeomorph.isLocalHomeomorphOn c.symm).mono
      (singleton_subset_iff.mpr hc)
  have hcf := hg.of_comp_right hci
  have himage : c.symm '' {c x} = {x} := by rw [image_singleton, c.left_inv hx]
  rw [himage] at hcf
  have hdloc : IsLocalHomeomorphOn d (f '' {x}) := by
    apply (IsLocalHomeomorphOn.OpenPartialHomeomorph.isLocalHomeomorphOn d).mono
    simpa only [image_singleton, singleton_subset_iff] using hfx
  obtain ⟨e, he, hef⟩ := (hcf.of_comp_left hdloc (fun _ _ => hf.continuous.continuousAt))
    x (mem_singleton x)
  exact ⟨e, he, hef.symm⟩

/-- Criticality agrees between fixed and point-centred chart expressions. -/
theorem fixed_chart_deriv_ne_zero_iff_centered
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (p : M) (q : N) (x : M)
    (hx : x ∈ (chartAt ℂ p).source) (hfx : f x ∈ (chartAt ℂ q).source) :
    deriv (chartAt ℂ q ∘ f ∘ (chartAt ℂ p).symm) (chartAt ℂ p x) ≠ 0 ↔
      deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0 := by
  constructor
  · intro hd
    obtain ⟨e, hxe, he⟩ := local_homeomorph_of_fixed_chart_deriv_ne_zero f hf p q x hx hfx hd
    exact fixed_chart_deriv_ne_zero_of_local_homeomorph f hf x (f x) x
      (mem_chart_source ℂ x) (mem_chart_source ℂ (f x)) e he hxe
  · intro hd
    obtain ⟨e, hxe, he⟩ := surface_local_homeomorph_of_chart_deriv_ne_zero f hf x hd
    exact fixed_chart_deriv_ne_zero_of_local_homeomorph f hf p q x hx hfx e he hxe

/-- Finiteness on a compact coordinate region expressed using the
point-centred derivative employed by the system pullback theorems. -/
theorem finite_centered_critical_points_in_chart_image
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (ho : IsOpenMap f)
    (p : M) (q : N) (K : Set ℂ) (hK : IsCompact K)
    (hsub : K ⊆ (chartAt ℂ p).target ∩
      (chartAt ℂ p).symm ⁻¹' (f ⁻¹' (chartAt ℂ q).source)) :
    {x ∈ (chartAt ℂ p).symm '' K |
      deriv (surfaceMapInCharts f x) (chartAt ℂ x x) = 0}.Finite := by
  have hfin := (finite_critical_points_fixed_surface_coordinates f hf ho p q K hK hsub).image
    (chartAt ℂ p).symm
  apply hfin.subset
  rintro x ⟨⟨w, hw, rfl⟩, hzero⟩
  refine ⟨w, ⟨hw, ?_⟩, rfl⟩
  by_contra hne
  have hcomp := fixed_chart_deriv_ne_zero_iff_centered f hf p q ((chartAt ℂ p).symm w)
    ((chartAt ℂ p).symm.map_source (hsub hw).1) (hsub hw).2
  apply (hcomp.mp ?_) hzero
  simpa only [(chartAt ℂ p).right_inv (hsub hw).1] using hne

end MCWDClassification
