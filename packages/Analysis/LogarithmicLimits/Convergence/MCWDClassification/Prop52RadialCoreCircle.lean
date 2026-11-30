module
public import MCWDClassification.Prop52ActualMarkedHeightLeaf
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification

/-- A global height leaf through a point of the marked height-band component
lies in that component. No compactness or foliation uniqueness is assumed. -/
theorem prop52_levelComponent_subset_height_component
    {M : Type*} [TopologicalSpace M] (u : M → ℝ) (l r : ℝ) (B : Set M) (a : M)
    (ha : a ∈ B) (hB : B = connectedComponentIn (u ⁻¹' Ioo l r) a) :
    levelComponent u a ⊆ B := by
  have haBand : u a ∈ Ioo l r := by
    rw [hB] at ha
    exact connectedComponentIn_subset (u ⁻¹' Ioo l r) a ha
  rw [hB]
  apply (isConnected_levelComponent u a).isPreconnected.subset_connectedComponentIn (mem_levelComponent u a)
  intro x hx
  change u x ∈ Ioo l r
  rw [show u x = u a from levelComponent_subset u a hx]
  exact haBand

/-- The ACTUAL radial annulus coordinate identifies the whole global height
leaf through its base point with the inverse image of the central circle.
Connected circle fibres and the given radial law prove the equality. -/
theorem prop52_radial_core_circle_eq_height_component
    {M : Type*} [TopologicalSpace M] (B : TopologicalSpace.Opens M) (u : M → ℝ)
    (a : B) (l r k ρ : ℝ) (hk : 0 < k)
    (hB : (B : Set M) = connectedComponentIn (u ⁻¹' Ioo l r) (a : M))
    (e : OpenPartialHomeomorph B ℂ) (heS : e.source = univ)
    (heT : e.target = {w : ℂ | ρ < ‖w‖ ∧ ‖w‖ < 1})
    (hNorm : ∀ x : B, ‖e x‖ = Real.exp (-k * (u x - l))) :
    levelComponent u (a : M) = (fun ζ : ℂ => (e.symm ζ : M)) '' sphere (0 : ℂ) ‖e a‖ := by
  have haS : a ∈ e.source := heS.symm ▸ mem_univ a
  have haT := e.map_source haS
  have hSphere : sphere (0 : ℂ) ‖e a‖ ⊆ e.target := by
    intro ζ hζ
    rw [heT] at haT ⊢
    have heq : ‖ζ‖ = ‖e a‖ := mem_sphere_zero_iff_norm.mp hζ
    change ρ < ‖ζ‖ ∧ ‖ζ‖ < 1
    rw [heq]
    exact ⟨haT.1, haT.2⟩
  have hheight (x : B) (h : ‖e x‖ = ‖e a‖) : u x = u a := by
    have harg : -k * (u x - l) = -k * (u a - l) :=
      Real.exp_injective ((hNorm x).symm.trans (h.trans (hNorm a)))
    have hcancel := mul_left_cancel₀ (neg_ne_zero.mpr hk.ne') harg
    linarith
  have hcont : ContinuousOn (fun ζ : ℂ => (e.symm ζ : M)) (sphere (0 : ℂ) ‖e a‖) :=
    continuous_subtype_val.comp_continuousOn (e.continuousOn_symm.mono hSphere)
  have hconnected := (isConnected_sphere (by simp : 1 < Module.rank ℝ ℂ) 0 (norm_nonneg (e a))).isPreconnected.image _ hcont
  have hbase : (a : M) ∈ (fun ζ : ℂ => (e.symm ζ : M)) '' sphere (0 : ℂ) ‖e a‖ :=
    ⟨e a, by simp only [mem_sphere_zero_iff_norm], by
      change (e.symm (e a) : M) = (a : M)
      rw [e.left_inv haS]⟩
  have hsubset : (fun ζ : ℂ => (e.symm ζ : M)) '' sphere (0 : ℂ) ‖e a‖ ⊆ levelComponent u (a : M) := by
    apply hconnected.subset_connectedComponentIn hbase
    rintro x ⟨ζ, hζ, rfl⟩
    apply hheight (e.symm ζ)
    rw [e.right_inv (hSphere hζ)]
    exact mem_sphere_zero_iff_norm.mp hζ
  apply Subset.antisymm _ hsubset
  intro x hx
  have hxB := prop52_levelComponent_subset_height_component u l r B a a.property hB hx
  let x' : B := ⟨x, hxB⟩
  have huEq : u x' = u a := levelComponent_subset u (a : M) hx
  refine ⟨e x', ?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm, hNorm x', hNorm a, huEq]
  · change (e.symm (e x') : M) = x
    rw [e.left_inv (heS.symm ▸ mem_univ x')]
end MCWDClassification

