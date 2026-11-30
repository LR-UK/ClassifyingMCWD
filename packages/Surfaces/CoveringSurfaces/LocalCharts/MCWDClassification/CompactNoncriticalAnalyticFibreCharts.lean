module
public import MCWDClassification.CompactAnalyticUniformValence
public import MCWDClassification.PhysicalBoundaryBranchGerms
@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology
namespace MCWDClassification

/-- Actual noncritical analyticity on a compact source derives finite fibres
and exhaustive physical inverse-chart branches. No global properness or
finite-fibre hypothesis is supplied. Original source-fibre labels are kept. -/
theorem compact_noncritical_analytic_image_finite_branches
    {f : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hf : AnalyticOnNhd ℂ f K) (hd : ∀ p ∈ K,deriv f p ≠ 0) (y : ℂ) :
    let B := K ∩ f ⁻¹' {y}
    ∃ _hB : B.Finite,∃ q : B → OpenPartialHomeomorph ℂ ℂ,
      (∀ p : B,p.val ∈ (q p).source ∧ y ∈ (q p).target ∧ (q p : ℂ → ℂ) = f ∧
        AnalyticOnNhd ℂ (q p) (q p).source ∧ AnalyticOnNhd ℂ (q p).symm (q p).target) ∧
      ∀ᶠ w in 𝓝 y,w ∈ f '' K ↔ w ∈ ⋃ p : B,f '' (K ∩ (q p).source) := by
  let B := K ∩ f ⁻¹' {y}
  have hnc : ∀ p ∈ K,¬ ∀ᶠ z in 𝓝 p,f z = f p := by
    intro p hp heq
    apply hd p hp
    have heq' : f =ᶠ[𝓝 p] (fun _ => f p) := heq
    simpa only [deriv_const] using heq'.deriv_eq
  obtain ⟨N,hN⟩ := exists_uniform_fibre_encard_bound_on_compact f hK hf hnc
  have hB : B.Finite := Set.finite_of_encard_le_coe (hN y)
  obtain ⟨_,q,_,hq,_⟩ := exists_compact_conformal_chart_fragment_cover hK hf hd
  let Q := fun p : B => q ⟨p.val,p.property.1⟩
  have hpQ (p : B) : p.val ∈ (Q p).source := (hq ⟨p.val,p.property.1⟩).2.1
  refine ⟨hB,Q,?_,?_⟩
  · intro p
    have hh := hq ⟨p.val,p.property.1⟩
    have hyQ := (Q p).map_source (hpQ p)
    have hQf : (Q p : ℂ → ℂ) = f := hh.2.2.2.1
    rw [hQf,show f p.val = y from p.property.2] at hyQ
    exact ⟨hpQ p,hyQ,hQf,hh.2.2.2.2.1,hh.2.2.2.2.2⟩
  · apply compact_image_eventually_eq_union_local_images hK hf.continuousOn
      (fun p => (Q p).source) (fun p => (Q p).open_source)
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p,hp⟩,hpQ ⟨p,hp⟩⟩
end MCWDClassification
