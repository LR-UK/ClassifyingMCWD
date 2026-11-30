module
public import MCWDClassification.LocallyInjectiveJordanSubcurve
public import MCWDClassification.NoncriticalEmbeddedArcNoJordanCurve
public import MCWDClassification.ArcInteriorFiniteAvoidance

@[expose] public section
noncomputable section
open Set Function Filter Schoenflies
open scoped Topology
namespace MCWDClassification

/-- A continuous locally injective interval curve contained in an embedded
interval is injective. This reuses the proved least-repeat Jordan-subcurve
lemma and the proved no-Jordan obstruction for an embedded interval. -/
theorem locally_injective_interval_into_embedded_interval_injective
    (F : C(Icc (0 : ℝ) 1,ℂ)) (hF : IsLocallyInjective F)
    (γ : ℝ → ℂ) (a b : ℝ) (hcγ : ContinuousOn γ (Icc a b))
    (hiγ : InjOn γ (Icc a b)) (hm : range F ⊆ γ '' Icc a b) : Injective F := by
  classical
  by_contra hn
  have hre : ∃ x y,x ≠ y ∧ F x = F y := by
    by_contra h
    apply hn
    intro x y he
    by_contra hne
    exact h ⟨x,y,hne,he⟩
  obtain ⟨J,hJsub,hJ⟩ := exists_jordan_subcurve_of_locallyInjective F hF hre
  exact (not_isJordanCurve_of_noncritical_map_to_embedded_interval
    (f := fun z : ℂ => z) γ a b hcγ hiγ
    (fun p _ => analyticAt_id) (fun p _ => by simp)
    (fun p hp => hm (hJsub hp))) hJ

/-- Analytic local injectivity along a parametrized source arc, together
with an embedded target interval, gives global injectivity on that arc.
No global properness or injectivity of the ambient meromorphic map is used. -/
theorem analytic_map_on_parametrized_arc_injective
    {f : ℂ → ℂ} (β : C(Icc (0 : ℝ) 1,ℂ)) (hβ : Injective β)
    (hf : ∀ p ∈ range β,AnalyticAt ℂ f p)
    (hd : ∀ p ∈ range β,deriv f p ≠ 0)
    (γ : ℝ → ℂ) (a b : ℝ) (hcγ : ContinuousOn γ (Icc a b))
    (hiγ : InjOn γ (Icc a b)) (hm : MapsTo f (range β) (γ '' Icc a b)) :
    InjOn f (range β) := by
  let F : C(Icc (0 : ℝ) 1,ℂ) := ⟨fun t => f (β t),
    continuous_iff_continuousAt.mpr (fun t =>
      (hf (β t) (mem_range_self t)).continuousAt.comp β.continuous.continuousAt)⟩
  have hFi : IsLocallyInjective F := by
    intro t
    obtain ⟨V,hV,hVi⟩ := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero
      (hf (β t) (mem_range_self t))).mpr (hd (β t) (mem_range_self t))
    obtain ⟨O,hOV,hOo,htO⟩ := mem_nhds_iff.mp hV
    refine ⟨β ⁻¹' O,hOo.preimage β.continuous,htO,?_⟩
    intro x hx y hy he
    exact hβ (hVi (hOV hx) (hOV hy) he)
  have hFrange : range F ⊆ γ '' Icc a b := by
    rintro z ⟨t,rfl⟩
    exact hm (mem_range_self t)
  have hFInjective := locally_injective_interval_into_embedded_interval_injective F hFi γ a b hcγ hiγ hFrange
  rintro x ⟨s,rfl⟩ y ⟨t,rfl⟩ he
  exact congrArg β (hFInjective he)

/-- The SAME source and target embedded arcs in the native physical plane
suffice. Their actual continuous injective interval parameters are extracted
from IsArcBetween and transported by the retained plane homeomorphism. -/
theorem analytic_map_between_embedded_arcs_injective
    (H : ℂ ≃ₜ Plane) {f : ℂ → ℂ} {S A : Set ℂ} {p q r s : ℂ}
    (hS : IsArcBetween (H '' S) (H p) (H q))
    (hA : IsArcBetween (H '' A) (H r) (H s))
    (hf : ∀ z ∈ S,AnalyticAt ℂ f z) (hd : ∀ z ∈ S,deriv f z ≠ 0)
    (hm : MapsTo f S A) : InjOn f S := by
  obtain ⟨g,hgc,hgi,hgimage,_hgp,_hgq⟩ := hS
  obtain ⟨k,hkc,hki,hkimage,_hkr,_hks⟩ := hA
  let β : C(Icc (0 : ℝ) 1,ℂ) :=
    ⟨fun t => H.symm (g t),H.symm.continuous.comp hgc.domRestrict⟩
  have hβi : Injective β := by
    intro x y h
    exact Subtype.ext (hgi x.property y.property (H.symm.injective h))
  have hβrange : range β = S := by
    have h : range β = H.symm '' (g '' Icc (0 : ℝ) 1) := by
      ext z
      constructor
      · rintro ⟨t,rfl⟩
        exact ⟨g t,mem_image_of_mem g t.property,rfl⟩
      · rintro ⟨w,⟨t,ht,rfl⟩,rfl⟩
        exact ⟨⟨t,ht⟩,rfl⟩
    rw [h,hgimage]
    simp only [image_image,H.symm_apply_apply,image_id']
  let γ : ℝ → ℂ := fun t => H.symm (k t)
  have hγc : ContinuousOn γ (Icc (0 : ℝ) 1) := H.symm.continuous.comp_continuousOn hkc
  have hγi : InjOn γ (Icc (0 : ℝ) 1) := by
    intro x hx y hy h
    exact hki hx hy (H.symm.injective h)
  have hγimage : γ '' Icc (0 : ℝ) 1 = A := by
    calc
      γ '' Icc (0 : ℝ) 1 = H.symm '' (k '' Icc (0 : ℝ) 1) :=
        (image_image H.symm k _).symm
      _ = H.symm '' (H '' A) := congrArg (fun E : Set Plane => H.symm '' E) hkimage
      _ = A := by simp only [image_image,H.symm_apply_apply,image_id']
  have hi := analytic_map_on_parametrized_arc_injective β hβi
    (fun z hz => hf z (hβrange ▸ hz)) (fun z hz => hd z (hβrange ▸ hz))
    γ 0 1 hγc hγi (fun z hz => hγimage.symm ▸ hm (hβrange ▸ hz))
  simpa only [hβrange] using hi

end MCWDClassification
