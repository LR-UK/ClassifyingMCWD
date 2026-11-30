module
public import MCWDClassification.MeromorphicPhysicalBoundaryImage
@[expose] public section
noncomputable section
open Set Function Filter Metric
open scoped Topology
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The frontier, WITHIN the whole physical image, of its relative interior
part is supported on the image of the ORIGINAL finite frontier/circle
intersections. Compactness of the mapped circle portion gives the support;
no target edge, incidence or finite relative-frontier premise is assumed. -/
theorem forwardComponent_relative_physical_frontier_finite
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1)) (a : ℂ) (R : ℝ)
    (hfinite : (frontier ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩
      sphere (0 : ℂ) R).Finite) :
    let U := (f.forwardComponent z n : Set ℂ)
    let W := U ∩ f.representative ⁻¹' Ω
    let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
    let S := f.representative '' frontier C
    S ⊆ closure Ω ∧
    ∃ E : Set ℂ,E.Finite ∧ E = f.representative '' (frontier W ∩ sphere (0 : ℂ) R) ∧
      frontier ((Subtype.val : S → ℂ) ⁻¹' Ω) ⊆ (Subtype.val : S → ℂ) ⁻¹' E ∧
      (frontier ((Subtype.val : S → ℂ) ⁻¹' Ω)).Finite := by
  let U := (f.forwardComponent z n : Set ℂ)
  let W := U ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  let S := f.representative '' frontier C
  let T : Set S := (Subtype.val : S → ℂ) ⁻¹' Ω
  let K := frontier C ∩ sphere (0 : ℂ) R
  let E := f.representative '' (frontier W ∩ sphere (0 : ℂ) R)
  have hW : IsOpen W := f.forwardComponent_target_preimage_isOpen hz n hΩ
  have hCW : C ⊆ W := (connectedComponentIn_subset _ _).trans inter_subset_left
  have hclW := f.forwardComponent_compact_target_preimage_closure hn hz n Ω hΩk hΩV
  obtain ⟨hclC,hclCr,_⟩ := f.forwardComponent_compact_target_radial_cut_area hn hz n Ω hΩk hΩV a R
  have hfrontK : IsCompact (frontier C) := hclC.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hK : IsCompact K := hfrontK.inter_right isClosed_sphere
  have hKreg : K ⊆ f.regularSet :=
    inter_subset_left.trans (frontier_subset_closure.trans hclCr)
  have hclosed : IsClosed (f.representative '' K) :=
    (hK.image_of_continuousOn (f.analyticOnNhd_regularSet.continuousOn.mono hKreg)).isClosed
  have hSΩ : S ⊆ closure Ω := by
    rintro y ⟨p,hp,rfl⟩
    have hh : p ∈ closure W := closure_mono hCW (frontier_subset_closure hp)
    exact (hclW ▸ hh).2
  have himage : (Subtype.val : S → ℂ) '' T = S ∩ Ω := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.property,hx⟩
    · rintro ⟨hyS,hyΩ⟩
      exact ⟨⟨y,hyS⟩,hyΩ,rfl⟩
  have hrel := f.forwardComponent_radial_cut_relative_image_eq hn hz n hΩ hΩk hΩV a R
  have hrelK : S ∩ Ω ⊆ f.representative '' K := by
    rw [hrel.1]
    apply image_mono
    intro p hp
    exact ⟨hp.1,hrel.2 hp⟩
  have hclrel : closure (S ∩ Ω) ⊆ f.representative '' K := closure_minimal hrelK hclosed
  have hsupport : frontier T ⊆ (Subtype.val : S → ℂ) ⁻¹' E := by
    intro x hx
    have hxcl : x.val ∈ closure (S ∩ Ω) := by
      rw [←himage]
      exact image_closure_subset_closure_image continuous_subtype_val
        ⟨x,frontier_subset_closure hx,rfl⟩
    obtain ⟨p,hp,hpx⟩ := hclrel hxcl
    have hxnot : x.val ∉ Ω := by
      have hTo : IsOpen T := hΩ.preimage continuous_subtype_val
      rw [hTo.frontier_eq] at hx
      exact hx.2
    have hpclW : p ∈ closure W := closure_mono hCW (frontier_subset_closure hp.1)
    have hpnotW : p ∉ W := by
      intro hpW
      exact hxnot (hpx ▸ hpW.2)
    have hpfrontW : p ∈ frontier W := by
      rw [hW.frontier_eq]
      exact ⟨hpclW,hpnotW⟩
    exact ⟨p,⟨hpfrontW,hp.2⟩,hpx⟩
  have hE : E.Finite := hfinite.image f.representative
  have hEpre : ((Subtype.val : S → ℂ) ⁻¹' E).Finite :=
    hE.preimage (fun _ _ _ _ h => Subtype.ext h)
  exact ⟨hSΩ,E,hE,rfl,hsupport,hEpre.subset hsupport⟩
end WanderingDynamics.PlaneMeromorphicMap
